import OMAStatements.S_mo_211153

open MvPolynomial OMA.S_mo_211153
open scoped nonZeroDivisors Cardinal Matrix

namespace OMA.P_mo_211153

/-! ### Section 1: Krull dimension of integral extensions and Nagata Noether normalization -/

lemma ringKrullDim_eq_of_isIntegral {S A : Type*} [CommRing S] [CommRing A]
    [Algebra S A] [Algebra.IsIntegral S A] (hinj : Function.Injective (algebraMap S A)) :
    ringKrullDim A = ringKrullDim S := by
  by_cases hS : Nontrivial S
  · have hA : Nontrivial A := hinj.nontrivial
    have : Nonempty (PrimeSpectrum S) := inferInstance
    have : Nonempty (PrimeSpectrum A) := inferInstance
    apply le_antisymm
    · rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
      refine WithBot.coe_le_coe.mpr (iSup_le fun l => ?_)
      let l' : LTSeries (PrimeSpectrum S) :=
        l.map (PrimeSpectrum.comap (algebraMap S A)) fun p q hpq =>
          Ideal.IsIntegral.comap_lt_comap (R := S) (A := A) hpq
      exact le_iSup (fun s : LTSeries (PrimeSpectrum S) => (s.length : ℕ∞)) l'
    · rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
      refine WithBot.coe_le_coe.mpr (iSup_le fun l => ?_)
      have hex : ∀ (k : ℕ) (s : LTSeries (PrimeSpectrum S)), s.length = k →
          ∃ t : LTSeries (PrimeSpectrum A), t.length = k ∧
            (t (Fin.last t.length)).asIdeal.comap (algebraMap S A) =
              (s (Fin.last s.length)).asIdeal := by
        intro k
        induction k with
        | zero =>
          intro s hs
          have hbot : (⊥ : Ideal A).comap (algebraMap S A) ≤ (s (Fin.last s.length)).asIdeal := by
            intro x hx
            rw [Ideal.mem_comap, Ideal.mem_bot] at hx
            have hx0 : x = 0 := hinj (by simpa using hx)
            subst hx0; exact zero_mem _
          obtain ⟨P, _, hP_prime, hP_comap⟩ :=
            Ideal.exists_ideal_over_prime_of_isIntegral (R := S) (S := A)
              (s (Fin.last s.length)).asIdeal (⊥ : Ideal A) hbot
          refine ⟨RelSeries.singleton _ ⟨P, hP_prime⟩, rfl, ?_⟩
          exact hP_comap
        | succ k ih =>
          intro s hs
          let s_init : LTSeries (PrimeSpectrum S) := s.eraseLast
          have hs_init : s_init.length = k := by
            simp [s_init, RelSeries.eraseLast_length, hs]
          obtain ⟨t_init, ht_len, ht_last⟩ := ih s_init hs_init
          have hstep_last : s_init (Fin.last s_init.length) < s (Fin.last s.length) := by
            have hstep := s.step ⟨k, by omega⟩
            have h1 : s_init (Fin.last s_init.length) = s ⟨k, by omega⟩ := by
              have hle : s_init.length + 1 ≤ s.length + 1 := by simp [hs, hs_init]
              change s (Fin.castLE hle (Fin.last s_init.length)) = s ⟨k, by omega⟩
              congr 1; ext; simp [hs_init]
            have h2 : s (Fin.last s.length) = s ⟨k + 1, by omega⟩ := by
              congr 1; ext; simp [hs]
            rw [h1, h2]
            exact hstep
          have hlast_le :
              (t_init (Fin.last t_init.length)).asIdeal.comap (algebraMap S A) ≤
                (s (Fin.last s.length)).asIdeal := by
            rw [ht_last]
            exact le_of_lt hstep_last
          obtain ⟨Q, hQ_ge, hQ_prime, hQ_comap⟩ :=
            Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (R := S) (S := A)
              (s (Fin.last s.length)).asIdeal (t_init (Fin.last t_init.length)).asIdeal hlast_le
          have hQ_lt : t_init.last < ⟨Q, hQ_prime⟩ := by
            refine lt_of_le_of_ne hQ_ge ?_
            intro heq
            have hsame : (s_init (Fin.last s_init.length)).asIdeal =
                (s (Fin.last s.length)).asIdeal := by
              rw [← ht_last, show t_init (Fin.last t_init.length) = t_init.last from rfl,
                heq, ← hQ_comap]
            exact ne_of_lt hstep_last (PrimeSpectrum.ext hsame)
          let t' := t_init.snoc ⟨Q, hQ_prime⟩ hQ_lt
          refine ⟨t', by dsimp only [t']; rw [RelSeries.snoc_length, ht_len], ?_⟩
          have htl : t' (Fin.last t'.length) = ⟨Q, hQ_prime⟩ :=
            RelSeries.last_snoc t_init ⟨Q, hQ_prime⟩ hQ_lt
          rw [htl]
          exact hQ_comap
      obtain ⟨t, ht_len, _⟩ := hex l.length l rfl
      rw [← ht_len]
      exact le_iSup (fun u : LTSeries (PrimeSpectrum A) => (u.length : ℕ∞)) t
  · rw [not_nontrivial_iff_subsingleton] at hS
    have : Subsingleton S := hS
    have : Subsingleton A := Module.subsingleton S A
    rw [ringKrullDim_eq_bot_of_subsingleton, ringKrullDim_eq_bot_of_subsingleton]

lemma base_m_injective {m : ℕ} (hm : 0 < m) :
    ∀ {k : ℕ} {a b : Fin k → ℕ},
      (∀ i, a i < m) → (∀ i, b i < m) →
      (∑ i : Fin k, a i * m ^ (i : ℕ)) = (∑ i : Fin k, b i * m ^ (i : ℕ)) → a = b := by
  intro k
  induction k with
  | zero =>
    intro a b _ _ _
    funext i; exact Fin.elim0 i
  | succ k ih =>
    intro a b ha hb hsum
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc,
      ← Finset.sum_mul] at hsum
    have h0 : a 0 = b 0 := by
      have := congrArg (· % m) hsum
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at this
      exact this
    have htail : (∑ x : Fin k, a x.succ * m ^ (x : ℕ)) =
        (∑ x : Fin k, b x.succ * m ^ (x : ℕ)) := by
      rw [h0] at hsum
      have hmul := Nat.add_left_cancel hsum
      exact Nat.eq_of_mul_eq_mul_right hm hmul
    have hsucc : (fun x : Fin k => a x.succ) = (fun x : Fin k => b x.succ) :=
      ih (fun x => ha x.succ) (fun x => hb x.succ) htail
    funext i
    refine Fin.cases h0 (fun j => congrFun hsucc j) i

lemma polynomial_monic_C_add_X_pow {R : Type*} [CommRing R] [Nontrivial R]
    (r : R) {e : ℕ} (he : 0 < e) :
    (Polynomial.C r + Polynomial.X ^ e).Monic ∧
      (Polynomial.C r + Polynomial.X ^ e).natDegree = e := by
  have hlt_deg : (Polynomial.C r).degree < (Polynomial.X ^ e : Polynomial R).degree := by
    refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    rw [Polynomial.degree_X_pow]
    exact_mod_cast he
  have hlt : (Polynomial.C r).natDegree < (Polynomial.X ^ e : Polynomial R).natDegree := by
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
    exact he
  refine ⟨?_, ?_⟩
  · exact (Polynomial.monic_X_pow e).add_of_right hlt_deg
  · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

lemma nagata_noether_normalization {K : Type} [Field K] :
    ∀ (k : ℕ) {A : Type} [CommRing A] [IsDomain A] [Algebra K A] (g : Fin k → A),
      Algebra.adjoin K (Set.range g) = ⊤ →
      ∃ (r : ℕ) (φ : MvPolynomial (Fin r) K →ₐ[K] A),
        Function.Injective φ ∧ φ.toRingHom.IsIntegral := by
  intro k
  induction k with
  | zero =>
    intro A _ _ _ g hg
    refine ⟨0, MvPolynomial.aeval Fin.elim0, ?_, ?_⟩
    · intro p q hpq
      have hp : p = C (coeff 0 p) := by
        ext s; have hs : s = 0 := by ext i; exact Fin.elim0 i
        subst hs; simp
      have hq : q = C (coeff 0 q) := by
        ext s; have hs : s = 0 := by ext i; exact Fin.elim0 i
        subst hs; simp
      rw [hp, hq, aeval_C, aeval_C] at hpq
      rw [hp, hq, (algebraMap K A).injective hpq]
    · intro a
      have ha : a ∈ Algebra.adjoin K (∅ : Set A) := by
        rw [← Set.range_eq_empty g, hg]; trivial
      rw [Algebra.adjoin_empty] at ha
      obtain ⟨c, rfl⟩ := ha
      have hEq : (MvPolynomial.aeval Fin.elim0).toRingHom (C c) = algebraMap K A c := by simp
      refine ⟨Polynomial.X - Polynomial.C (C c), Polynomial.monic_X_sub_C _, ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, hEq]
      exact sub_self _
  | succ k ih =>
    intro A _ _ _ g hg
    by_cases hind : AlgebraicIndependent K g
    · refine ⟨k + 1, MvPolynomial.aeval g, hind, ?_⟩
      intro a
      have ha : a ∈ (MvPolynomial.aeval (R := K) g).range := by
        rw [MvPolynomial.aeval_range, hg]; trivial
      obtain ⟨p, rfl⟩ := ha
      refine ⟨(Polynomial.X - Polynomial.C p : Polynomial (MvPolynomial (Fin (k + 1)) K)),
        Polynomial.monic_X_sub_C _, ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_self]
    · rw [AlgebraicIndependent] at hind
      have hker : ∃ P : MvPolynomial (Fin (k + 1)) K, P ≠ 0 ∧ MvPolynomial.aeval g P = 0 := by
        by_contra hall
        push Not at hall
        apply hind
        intro p q hpq
        have hsub : MvPolynomial.aeval g (p - q) = 0 := by rw [map_sub, hpq, sub_self]
        by_contra hne
        exact hall (p - q) (sub_ne_zero.mpr hne) hsub
      obtain ⟨P, hP0, hPg⟩ := hker
      set m : ℕ := P.totalDegree + 1
      have hm : 0 < m := Nat.succ_pos _
      let wt : (Fin (k + 1) →₀ ℕ) → ℕ := fun α => ∑ i : Fin (k + 1), α i * m ^ (i : ℕ)
      have hsupp_ne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP0
      obtain ⟨α₀, hα₀_mem, hα₀_max⟩ := Finset.exists_max_image P.support wt hsupp_ne
      have hα_lt : ∀ α ∈ P.support, ∀ i : Fin (k + 1), α i < m := by
        intro α hα i
        by_cases h0 : α i = 0
        · omega
        · have hi_mem : i ∈ α.support := Finsupp.mem_support_iff.mpr h0
          have h1 : α i ≤ α.sum (fun _ e => e) :=
            Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) hi_mem
          have h2 : α.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hα
          omega
      have hwt_lt : ∀ α ∈ P.support, α ≠ α₀ → wt α < wt α₀ := by
        intro α hα hne
        refine lt_of_le_of_ne (hα₀_max α hα) ?_
        intro heq
        apply hne
        ext i
        exact congrFun (base_m_injective hm (hα_lt α hα) (hα_lt α₀ hα₀_mem) heq) i
      let Rk := MvPolynomial (Fin k) K
      let sub : Fin (k + 1) → Polynomial Rk :=
        Fin.cases Polynomial.X (fun j => Polynomial.C (X j) + Polynomial.X ^ (m ^ (j.1 + 1)))
      let Q : Polynomial Rk := MvPolynomial.aeval sub P
      have hmon_term : ∀ (α : Fin (k + 1) →₀ ℕ) (c : K), c ≠ 0 →
          let term : Polynomial Rk := MvPolynomial.aeval sub (monomial α c)
          term.natDegree = wt α ∧ term.coeff (wt α) = C c := by
        intro α c hc
        dsimp only
        rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_succ]
        have hfac : ∀ j : Fin k,
            ((sub j.succ) ^ α j.succ).Monic ∧
              ((sub j.succ) ^ α j.succ).natDegree = α j.succ * m ^ (j.1 + 1) := by
          intro j
          have hsub_j : sub j.succ = Polynomial.C (X j) + Polynomial.X ^ (m ^ (j.1 + 1)) := rfl
          rw [hsub_j]
          have hpos : 0 < m ^ (j.1 + 1) := pow_pos hm _
          obtain ⟨hmon, hdeg⟩ := polynomial_monic_C_add_X_pow (X j : Rk) hpos
          refine ⟨hmon.pow _, ?_⟩
          rw [hmon.natDegree_pow, hdeg, mul_comm]
        have hprod_mon : (∏ j : Fin k, (sub j.succ) ^ α j.succ).Monic :=
          Polynomial.monic_prod_of_monic _ _ (fun j _ => (hfac j).1)
        have hprod_deg : (∏ j : Fin k, (sub j.succ) ^ α j.succ).natDegree =
            ∑ j : Fin k, α j.succ * m ^ (j.1 + 1) := by
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => (hfac j).1)]
          exact Finset.sum_congr rfl (fun j _ => (hfac j).2)
        have hX_mon : ((sub 0) ^ α 0).Monic := by
          simp [sub]
        have hX_deg : ((sub 0) ^ α 0).natDegree = α 0 * m ^ 0 := by
          simp [sub]
        have hall_mon : ((sub 0) ^ α 0 * ∏ j : Fin k, (sub j.succ) ^ α j.succ).Monic :=
          hX_mon.mul hprod_mon
        have hall_deg : ((sub 0) ^ α 0 * ∏ j : Fin k, (sub j.succ) ^ α j.succ).natDegree =
            wt α := by
          rw [hX_mon.natDegree_mul hprod_mon, hX_deg, hprod_deg,
            show wt α = α 0 * m ^ 0 + ∑ j : Fin k, α j.succ * m ^ (j.1 + 1) from
              Fin.sum_univ_succ _]
        have hCc : (C c : Rk) ≠ 0 := by simp [hc]
        have halg : (algebraMap K (Polynomial Rk)) c = Polynomial.C (C c) := rfl
        rw [halg]
        refine ⟨?_, ?_⟩
        · rw [Polynomial.natDegree_C_mul hCc, hall_deg]
        · rw [Polynomial.coeff_C_mul, ← hall_deg, Polynomial.coeff_natDegree,
            hall_mon.leadingCoeff, mul_one]
      have hQ_deg_coeff : Q.natDegree = wt α₀ ∧ Q.coeff (wt α₀) = C (P.coeff α₀) := by
        have hQ_sum : Q = ∑ α ∈ P.support, MvPolynomial.aeval sub (monomial α (P.coeff α)) := by
          change MvPolynomial.aeval sub P = _
          conv_lhs => rw [P.as_sum, map_sum]
        rw [hQ_sum, ← Finset.add_sum_erase _ _ hα₀_mem]
        have hc₀ : P.coeff α₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hα₀_mem
        obtain ⟨hd₀, hcoeff₀⟩ := hmon_term α₀ (P.coeff α₀) hc₀
        have hrest_deg : ∀ α ∈ P.support.erase α₀,
            (MvPolynomial.aeval sub (monomial α (P.coeff α))).natDegree < wt α₀ := by
          intro α hα
          have hmem := Finset.mem_of_mem_erase hα
          have hne := Finset.ne_of_mem_erase hα
          rw [(hmon_term α (P.coeff α) (MvPolynomial.mem_support_iff.mp hmem)).1]
          exact hwt_lt α hmem hne
        have hrest_lt :
            (∑ α ∈ P.support.erase α₀,
              MvPolynomial.aeval sub (monomial α (P.coeff α))).natDegree < wt α₀ ∨
            (∑ α ∈ P.support.erase α₀,
              MvPolynomial.aeval sub (monomial α (P.coeff α))) = 0 := by
          by_cases hsum0 :
              (∑ α ∈ P.support.erase α₀, MvPolynomial.aeval sub (monomial α (P.coeff α))) = 0
          · exact Or.inr hsum0
          · left
            have hle := Polynomial.natDegree_sum_le (P.support.erase α₀)
              (fun α => MvPolynomial.aeval sub (monomial α (P.coeff α)))
            have hne_er : (P.support.erase α₀).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              exact hsum0 (by simp [hemp])
            exact lt_of_le_of_lt hle ((Finset.sup_lt_iff (by
              obtain ⟨α, hα⟩ := hne_er
              exact lt_of_le_of_lt (Nat.zero_le _) (hrest_deg α hα))).mpr hrest_deg)
        rcases hrest_lt with hlt | h0
        · refine ⟨?_, ?_⟩
          · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (hd₀.symm ▸ hlt), hd₀]
          · rw [Polynomial.coeff_add, hcoeff₀,
              Polynomial.coeff_eq_zero_of_natDegree_lt hlt, add_zero]
        · rw [h0, add_zero]
          exact ⟨hd₀, hcoeff₀⟩
      have hc₀ : P.coeff α₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hα₀_mem
      let Q_mon : Polynomial Rk := Polynomial.C (C (P.coeff α₀)⁻¹) * Q
      have hQ_monic : Q_mon.Monic := by
        have hinv : (C (P.coeff α₀)⁻¹ : Rk) ≠ 0 := by simp [hc₀]
        rw [Polynomial.Monic, Polynomial.leadingCoeff,
          show Q_mon.natDegree = wt α₀ by
            rw [Polynomial.natDegree_C_mul hinv, hQ_deg_coeff.1],
          Polynomial.coeff_C_mul, hQ_deg_coeff.2, ← map_mul, inv_mul_cancel₀ hc₀, map_one]
      let y : Fin k → A := fun j => g j.succ - (g 0) ^ (m ^ (j.1 + 1))
      let A' : Subalgebra K A := Algebra.adjoin K (Set.range y)
      let evalY : Rk →ₐ[K] A' :=
        MvPolynomial.aeval (fun j : Fin k => (⟨y j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : A'))
      have hQ_eval : Polynomial.aeval (g 0) (Q_mon.map evalY.toRingHom) = 0 := by
        have hmap : Polynomial.aeval (g 0) (Q.map evalY.toRingHom) = MvPolynomial.aeval g P := by
          let ev : Polynomial Rk →ₐ[K] A :=
            ((Polynomial.aeval (R := A') (g 0)).restrictScalars K).comp
              ((Polynomial.mapAlgHom evalY).restrictScalars K)
          have haux : ev.comp (MvPolynomial.aeval sub) = MvPolynomial.aeval g := by
            apply MvPolynomial.algHom_ext
            intro i
            refine Fin.cases ?_ ?_ i
            · simp [ev, sub]
            · intro j
              simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
                MvPolynomial.aeval_X, sub, Fin.cases_succ, Polynomial.coe_mapAlgHom,
                Polynomial.map_C, Polynomial.map_X, map_add, map_pow,
                Polynomial.aeval_C, Polynomial.aeval_X, evalY, y, Subalgebra.algebraMap_eq, ev,
                AlgHom.coe_toRingHom, RingHom.comp_apply, Algebra.algebraMap_self,
                RingHom.id_apply]
              rw [MvPolynomial.aeval_X]
              dsimp only [Subalgebra.coe_val]
              ring
          exact AlgHom.congr_fun haux P
        have hmul : Polynomial.aeval (g 0) (Q_mon.map evalY.toRingHom) =
            (algebraMap K A (P.coeff α₀)⁻¹) * Polynomial.aeval (g 0) (Q.map evalY.toRingHom) := by
          rw [show Q_mon = Polynomial.C (C (P.coeff α₀)⁻¹) * Q from rfl,
            Polynomial.map_mul, Polynomial.map_C, map_mul, Polynomial.aeval_C]
          congr 1
          change (evalY (C (P.coeff α₀)⁻¹)).1 = algebraMap K A (P.coeff α₀)⁻¹
          rw [MvPolynomial.aeval_C]
          rfl
        rw [hmul, hmap, hPg, mul_zero]
      have hg0_int : IsIntegral A' (g 0) :=
        ⟨Q_mon.map evalY.toRingHom, hQ_monic.map _, hQ_eval⟩
      have hA_int : Algebra.IsIntegral A' A := by
        have hsub : Algebra.adjoin K (Set.range g) ≤ (integralClosure A' A).restrictScalars K := by
          rw [Algebra.adjoin_le_iff]
          rintro _ ⟨i, rfl⟩
          refine Fin.cases hg0_int (fun j => ?_) i
          have hgj : g j.succ = algebraMap A' A ⟨y j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ +
              (g 0) ^ (m ^ (j.1 + 1)) := by
            change g j.succ = y j + (g 0) ^ (m ^ (j.1 + 1))
            simp [y]
          change IsIntegral A' (g j.succ)
          rw [hgj]
          exact IsIntegral.add isIntegral_algebraMap (hg0_int.pow _)
        rw [hg] at hsub
        exact ⟨fun x => hsub (show x ∈ (⊤ : Subalgebra K A) from trivial)⟩
      have hA'_gen : Algebra.adjoin K (Set.range
          (fun j : Fin k => (⟨y j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : A'))) = ⊤ := by
        rw [eq_top_iff]
        intro ⟨x, hx⟩ _
        have hmap : Subalgebra.map A'.val
            (Algebra.adjoin K (Set.range
              (fun j : Fin k => (⟨y j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : A')))) = A' := by
          rw [AlgHom.map_adjoin, ← Set.range_comp]
          rfl
        have : x ∈ Subalgebra.map A'.val (Algebra.adjoin K (Set.range
            (fun j : Fin k => (⟨y j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : A')))) := hmap.symm ▸ hx
        obtain ⟨z, hz, hzx⟩ := this
        have : z = ⟨x, hx⟩ := Subtype.ext hzx
        exact this ▸ hz
      obtain ⟨r, φ', hφ'_inj, hφ'_int⟩ := ih _ hA'_gen
      refine ⟨r, A'.val.comp φ', Subtype.val_injective.comp hφ'_inj, ?_⟩
      let : Algebra (MvPolynomial (Fin r) K) A' := φ'.toRingHom.toAlgebra
      have : Algebra.IsIntegral (MvPolynomial (Fin r) K) A' := ⟨hφ'_int⟩
      let : Algebra (MvPolynomial (Fin r) K) A := (A'.val.comp φ').toRingHom.toAlgebra
      have : IsScalarTower (MvPolynomial (Fin r) K) A' A :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact (Algebra.IsIntegral.trans (R := MvPolynomial (Fin r) K) (A := A') (B := A)).isIntegral

lemma trdeg_eq_of_ringKrullDim_eq {K : Type} [Field K] {n d : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (hd : ringKrullDim (MvPolynomial (Fin n) K ⧸ I) = (d : WithBot ℕ∞)) :
    d ≤ n ∧ Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ I) = (d : Cardinal) := by
  let R := MvPolynomial (Fin n) K
  let A := R ⧸ I
  have hgen : Algebra.adjoin K (Set.range (fun i : Fin n => Ideal.Quotient.mk I (X i))) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hEq : Ideal.Quotient.mk I p =
        MvPolynomial.aeval (fun i : Fin n => Ideal.Quotient.mk I (X i)) p := by
      induction p using MvPolynomial.induction_on with
      | C c => simp; rfl
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp => simp [map_mul, hp]
    rw [hEq, ← MvPolynomial.aeval_range]
    exact ⟨p, rfl⟩
  obtain ⟨r, φ, hφ_inj, hφ_int⟩ := nagata_noether_normalization n _ hgen
  let : Algebra (MvPolynomial (Fin r) K) A := φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin r) K) A := ⟨hφ_int⟩
  have : IsScalarTower K (MvPolynomial (Fin r) K) A :=
    IsScalarTower.of_algebraMap_eq (fun c => (φ.commutes c).symm)
  have : FaithfulSMul (MvPolynomial (Fin r) K) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hφ_inj
  have hdim_eq : ringKrullDim A = (r : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_isIntegral (S := MvPolynomial (Fin r) K) (A := A) hφ_inj,
      MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_isField (Field.toIsField K), zero_add, Nat.card_fin]
  have hrd : r = d := by
    have h1 : (r : WithBot ℕ∞) = (d : WithBot ℕ∞) := hdim_eq.symm.trans hd
    exact_mod_cast h1
  have hdn : d ≤ n := by
    have hle : ringKrullDim A ≤ ringKrullDim R :=
      ringKrullDim_le_of_surjective _ Ideal.Quotient.mk_surjective
    rw [hd, MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_isField (Field.toIsField K), zero_add, Nat.card_fin] at hle
    exact_mod_cast hle
  have htr : Algebra.trdeg K A = (r : Cardinal) := by
    have hadd := trdeg_add_eq K (MvPolynomial (Fin r) K) (A := A)
    have halg : Algebra.trdeg (MvPolynomial (Fin r) K) A = 0 :=
      trdeg_eq_zero
    rw [halg, add_zero, MvPolynomial.trdeg_of_isDomain] at hadd
    simpa using hadd.symm
  exact ⟨hdn, hrd ▸ htr⟩

lemma not_le_of_prime_ne_same_dim {K : Type} [Field K] {n d : ℕ}
    (I₁ I₂ : Ideal (MvPolynomial (Fin n) K)) [I₁.IsPrime] [I₂.IsPrime]
    (hneq : I₁ ≠ I₂)
    (hd₁ : ringKrullDim (MvPolynomial (Fin n) K ⧸ I₁) = (d : WithBot ℕ∞))
    (hd₂ : ringKrullDim (MvPolynomial (Fin n) K ⧸ I₂) = (d : WithBot ℕ∞)) :
    ¬ (I₁ ≤ I₂) := by
  intro hle
  have hne_sub : ∃ p ∈ I₂, p ∉ I₁ := by
    by_contra hall
    push Not at hall
    exact hneq (le_antisymm hle hall)
  obtain ⟨p, hp2, hp1⟩ := hne_sub
  let f : (MvPolynomial (Fin n) K ⧸ I₁) →+* (MvPolynomial (Fin n) K ⧸ I₂) :=
    Ideal.Quotient.factor hle
  have hfsurj : Function.Surjective f := Ideal.Quotient.factor_surjective hle
  have hp_ne : Ideal.Quotient.mk I₁ p ≠ 0 := by
    intro h0; exact hp1 ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  have hp_nzd : Ideal.Quotient.mk I₁ p ∈ nonZeroDivisors (MvPolynomial (Fin n) K ⧸ I₁) :=
    mem_nonZeroDivisors_of_ne_zero hp_ne
  have hfp : f (Ideal.Quotient.mk I₁ p) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr hp2
  have hstep := ringKrullDim_succ_le_of_surjective f hfsurj hp_nzd hfp
  rw [hd₁, hd₂] at hstep
  have hnat : d + 1 ≤ d := by exact_mod_cast hstep
  omega

lemma leadForm_ne_zero {K : Type*} [CommRing K] {σ : Type*}
    {p : MvPolynomial σ K} (hp : p ≠ 0) :
    MvPolynomial.homogeneousComponent p.totalDegree p ≠ 0 := by
  have hsupp : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨s, hs, hmax⟩ :=
    Finset.exists_max_image p.support (fun t : σ →₀ ℕ => t.sum fun _ e => e) hsupp
  have hsdeg : s.degree = p.totalDegree := by
    apply le_antisymm
    · exact MvPolynomial.le_totalDegree hs
    · rw [MvPolynomial.totalDegree]
      exact Finset.sup_le fun t ht => hmax t ht
  intro h0
  have hc := congrArg (MvPolynomial.coeff s) h0
  rw [MvPolynomial.coeff_homogeneousComponent, if_pos hsdeg, MvPolynomial.coeff_zero] at hc
  exact MvPolynomial.mem_support_iff.mp hs hc

lemma trdeg_le_of_fin_alg_gen {K : Type} [Field K] {A : Type} [CommRing A] [IsDomain A]
    [Algebra K A] {n : ℕ} (ξ' : Fin n → A) (hgen : Algebra.adjoin K (Set.range ξ') = ⊤)
    (s : Finset (Fin n))
    (hs_alg : ∀ j : Fin n,
      IsAlgebraic (Algebra.adjoin K (Set.range (fun i : s => ξ' i.1))) (ξ' j)) :
    Algebra.trdeg K A ≤ (s.card : Cardinal) := by
  let B_s : Subalgebra K A := Algebra.adjoin K (Set.range (fun i : s => ξ' i.1))
  have halg_A : Algebra.IsAlgebraic B_s A := ⟨fun x => by
    have hx : x ∈ Algebra.adjoin K (Set.range ξ') := hgen.symm ▸ trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩; exact hs_alg j
    · intro c; exact isAlgebraic_algebraMap (algebraMap K B_s c)
    · intro u v _ _ hu hv; exact hu.add hv
    · intro u v _ _ hu hv; exact hu.mul hv⟩
  have htr_le := Algebra.IsAlgebraic.trdeg_le_cardinalMk K (A := A)
    (Set.range (fun i : s => ξ' i.1))
  refine htr_le.trans (le_trans Cardinal.mk_range_le ?_)
  rw [Cardinal.mk_fintype, Fintype.card_coe]

lemma trdeg_le_of_vanish_leadForm {K : Type} [Field K] {n d : ℕ}
    (I₁ : Ideal (MvPolynomial (Fin n) K)) [I₁.IsPrime]
    (htr : Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ I₁) = (d : Cardinal))
    {E : Type} [Field E] [Algebra K E]
    (ξ : Fin n → E)
    (hξ : ∀ p ∈ I₁,
      MvPolynomial.aeval ξ (MvPolynomial.homogeneousComponent p.totalDegree p) = 0) :
    Algebra.trdeg K (Algebra.adjoin K (Set.range ξ)) ≤ (d : Cardinal) := by
  classical
  let A_ξ := Algebra.adjoin K (Set.range ξ)
  let ξ' : Fin n → A_ξ := fun j => ⟨ξ j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hmax : ∃ s : Finset (Fin n),
      AlgebraicIndependent K (fun i : s => ξ' i.1) ∧
      ∀ j : Fin n, IsAlgebraic (Algebra.adjoin K (Set.range (fun i : s => ξ' i.1))) (ξ' j) := by
    let P : Finset (Fin n) → Prop := fun s => AlgebraicIndependent K (fun i : s => ξ' i.1)
    have hP0 : P ∅ := algebraicIndependent_empty_type
    let valid := Finset.univ.filter P
    have hne : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP0⟩⟩
    obtain ⟨s, hs_mem, hs_max⟩ := Finset.exists_max_image valid Finset.card hne
    have hs_ind : AlgebraicIndependent K (fun i : s => ξ' i.1) := (Finset.mem_filter.mp hs_mem).2
    refine ⟨s, hs_ind, fun j => ?_⟩
    by_cases hj : j ∈ s
    · exact isAlgebraic_algebraMap (⟨ξ' j, Algebra.subset_adjoin ⟨⟨j, hj⟩, rfl⟩⟩ :
        Algebra.adjoin K (Set.range (fun i : s => ξ' i.1)))
    · have hnot : ¬ AlgebraicIndependent K (fun i : (insert j s : Finset (Fin n)) => ξ' i.1) := by
        intro hind'
        have hmem' : insert j s ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind'⟩
        have hle := hs_max (insert j s) hmem'
        rw [Finset.card_insert_of_notMem hj] at hle
        omega
      by_contra hnalg
      apply hnot
      rw [AlgebraicIndependent]
      intro p q hpq
      have hsub : MvPolynomial.aeval
          (fun i : (insert j s : Finset (Fin n)) => ξ' i.1) (p - q) = 0 := by
        rw [map_sub, hpq, sub_self]
      by_contra hne
      have h0 : p - q ≠ 0 := sub_ne_zero.mpr hne
      let r : MvPolynomial (insert j s : Finset (Fin n)) K := p - q
      let j0 : (insert j s : Finset (Fin n)) := ⟨j, Finset.mem_insert_self j s⟩
      let eSub : {x : (insert j s : Finset (Fin n)) // x ≠ j0} ≃ s :=
        { toFun := fun x => ⟨x.1.1,
            (Finset.mem_insert.mp x.1.2).resolve_left (fun h => x.2 (Subtype.ext h))⟩
          invFun := fun x => ⟨⟨x.1, Finset.mem_insert_of_mem x.2⟩,
            fun h => hj (by have hval : x.1 = j := congrArg Subtype.val h; exact hval ▸ x.2)⟩
          left_inv := fun _ => by ext; rfl
          right_inv := fun _ => by ext; rfl }
      let eOpt : (insert j s : Finset (Fin n)) ≃ Option s :=
        ((Equiv.optionSubtypeNe j0).symm).trans (Equiv.optionCongr eSub)
      let poly : Polynomial (MvPolynomial s K) :=
        MvPolynomial.optionEquivLeft K s (MvPolynomial.renameEquiv K eOpt r)
      have hpoly0 : poly ≠ 0 := by
        intro hp0
        apply h0
        have h1 : (MvPolynomial.renameEquiv K eOpt) r = 0 :=
          (MvPolynomial.optionEquivLeft K s).injective (by rw [map_zero]; exact hp0)
        exact (MvPolynomial.renameEquiv K eOpt).injective (by rw [map_zero]; exact h1)
      let S_s := Algebra.adjoin K (Set.range (fun i : s => ξ' i.1))
      let evalS : MvPolynomial s K →ₐ[K] S_s :=
        MvPolynomial.aeval (fun i : s => (⟨ξ' i.1, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : S_s))
      have hevalS_inj : Function.Injective evalS := by
        intro u v huv
        apply hs_ind
        have hval : ∀ w : MvPolynomial s K,
            (evalS w).1 = MvPolynomial.aeval (fun i : s => ξ' i.1) w := by
          intro w
          change (S_s.val.comp evalS) w = _
          rw [MvPolynomial.comp_aeval]; rfl
        rw [← hval u, ← hval v, huv]
      have hmap_ne : poly.map evalS.toRingHom ≠ 0 := by
        intro hm0
        apply hpoly0
        refine Polynomial.ext fun k => hevalS_inj ?_
        have := congrArg (fun f : Polynomial S_s => f.coeff k) hm0
        simpa [Polynomial.coeff_map] using this
      have heval_zero : Polynomial.aeval (ξ' j) (poly.map evalS.toRingHom) = 0 := by
        have hcomp :
            ((Polynomial.aeval (R := S_s) (ξ' j)).restrictScalars K).comp
              (((Polynomial.mapAlgHom evalS).restrictScalars K).comp
                ((MvPolynomial.optionEquivLeft K s).toAlgHom.comp
                  (MvPolynomial.renameEquiv K eOpt).toAlgHom)) =
              MvPolynomial.aeval (fun i : (insert j s : Finset (Fin n)) => ξ' i.1) := by
          apply MvPolynomial.algHom_ext
          intro i
          by_cases hij : i = j0
          · subst hij
            have hnone : (Equiv.optionSubtypeNe j0).symm j0 = none :=
              (Equiv.symm_apply_eq _).mpr rfl
            have heopt : eOpt j0 = none := by
              change Equiv.optionCongr eSub ((Equiv.optionSubtypeNe j0).symm j0) = none
              rw [hnone]; rfl
            simp [heopt, j0]
          · have heopt : eOpt i = some (eSub ⟨i, hij⟩) := by
              change Equiv.optionCongr eSub ((Equiv.optionSubtypeNe j0).symm i) =
                some (eSub ⟨i, hij⟩)
              have hne_symm : (Equiv.optionSubtypeNe j0).symm i = some ⟨i, hij⟩ :=
                (Equiv.symm_apply_eq _).mpr rfl
              rw [hne_symm]; rfl
            simp [heopt, evalS, eSub, Subalgebra.algebraMap_eq]
        have := AlgHom.congr_fun hcomp r
        simpa [poly, r, hsub] using this
      exact hnalg ⟨poly.map evalS.toRingHom, hmap_ne, heval_zero⟩
  obtain ⟨s, hs_ind, hs_alg⟩ := hmax
  have hs_ind_E : AlgebraicIndependent K (fun i : s => ξ i.1) := by
    intro p q hpq
    apply hs_ind
    apply Subtype.ext
    have hval : ∀ u : MvPolynomial s K,
        (MvPolynomial.aeval (fun i : s => ξ' i.1) u).1 =
          MvPolynomial.aeval (fun i : s => ξ i.1) u := by
      intro u
      change (A_ξ.val.comp (MvPolynomial.aeval (fun i : s => ξ' i.1))) u = _
      rw [MvPolynomial.comp_aeval]
      rfl
    rw [hval, hval]; exact hpq
  have hs_le : s.card ≤ d := by
    by_contra hgt
    push Not at hgt
    have hdep : ¬ AlgebraicIndependent K (fun i : s => Ideal.Quotient.mk I₁ (X i.1)) := by
      intro hind'
      have hcard := hind'.cardinalMk_le_trdeg
      rw [htr, Cardinal.mk_fintype, Fintype.card_coe] at hcard
      have : s.card ≤ d := by exact_mod_cast hcard
      omega
    have hex : ∃ P : MvPolynomial s K, P ≠ 0 ∧
        MvPolynomial.aeval (fun i : s => Ideal.Quotient.mk I₁ (X i.1)) P = 0 := by
      by_contra hall; push Not at hall
      apply hdep
      intro p q hpq
      by_contra hne
      exact hall (p - q) (sub_ne_zero.mpr hne) (by rw [map_sub, hpq, sub_self])
    obtain ⟨P, hP0, hP_eval⟩ := hex
    let q : MvPolynomial (Fin n) K := MvPolynomial.rename Subtype.val P
    have hq_mem : q ∈ I₁ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hcomp : (Ideal.Quotient.mkₐ K I₁).comp (MvPolynomial.rename Subtype.val) =
          MvPolynomial.aeval (fun i : s => Ideal.Quotient.mk I₁ (X i.1)) := by
        apply MvPolynomial.algHom_ext; intro i; simp
      have := AlgHom.congr_fun hcomp P
      simpa [q] using this.trans hP_eval
    have hq_deg : q.totalDegree = P.totalDegree := by
      apply le_antisymm
      · exact MvPolynomial.totalDegree_rename_le Subtype.val P
      · rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun t ht => ?_
        have hmap_mem : Finsupp.mapDomain Subtype.val t ∈ q.support := by
          rw [MvPolynomial.mem_support_iff,
            MvPolynomial.coeff_rename_mapDomain _ Subtype.val_injective]
          exact MvPolynomial.mem_support_iff.mp ht
        have := MvPolynomial.le_totalDegree hmap_mem
        simpa [Finsupp.sum_mapDomain_index] using this
    have hlead : MvPolynomial.homogeneousComponent q.totalDegree q =
        MvPolynomial.rename Subtype.val (MvPolynomial.homogeneousComponent P.totalDegree P) := by
      rw [hq_deg, MvPolynomial.rename_homogeneousComponent]
    have hvan := hξ q hq_mem
    rw [hlead, MvPolynomial.aeval_rename] at hvan
    have hPlead0 : MvPolynomial.homogeneousComponent P.totalDegree P ≠ 0 := leadForm_ne_zero hP0
    exact hPlead0 (hs_ind_E (by simpa [Function.comp_def] using hvan))
  have hgen_Aξ : Algebra.adjoin K (Set.range ξ') = ⊤ := by
    rw [eq_top_iff]; intro y _
    have hm : Subalgebra.map A_ξ.val (Algebra.adjoin K (Set.range ξ')) = A_ξ := by
      rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
    have hy' : y.1 ∈ Subalgebra.map A_ξ.val (Algebra.adjoin K (Set.range ξ')) :=
      Eq.mpr (congrArg (y.1 ∈ ·) hm) y.2
    obtain ⟨z, hz, hzy⟩ := hy'
    exact (Subtype.ext hzy : z = y) ▸ hz
  exact (trdeg_le_of_fin_alg_gen ξ' hgen_Aξ s hs_alg).trans (by exact_mod_cast hs_le)


/-! ### Case 1: Gradient rank `< c` implies every `c × c` minor of `f : Fin c → I₁` is in `I₁` -/

lemma case1_small_gradient_rank {K : Type} [Field K] {n c : ℕ}
    (I₁ : Ideal (MvPolynomial (Fin n) K)) [I₁.IsPrime]
    (hrank :
      Module.finrank (FractionRing (MvPolynomial (Fin n) K ⧸ I₁))
        (Submodule.span (FractionRing (MvPolynomial (Fin n) K ⧸ I₁))
          { v : Fin n → FractionRing (MvPolynomial (Fin n) K ⧸ I₁) |
            ∃ g ∈ I₁, v = fun m =>
              algebraMap (MvPolynomial (Fin n) K ⧸ I₁)
                (FractionRing (MvPolynomial (Fin n) K ⧸ I₁))
                (Ideal.Quotient.mk I₁ (MvPolynomial.pderiv m g)) }) < c)
    (f : Fin c → MvPolynomial (Fin n) K) (hf : ∀ i, f i ∈ I₁) (σ : Fin c → Fin n) :
    jacobianMinor f σ ∈ I₁ := by
  let R := MvPolynomial (Fin n) K
  let A₁ := R ⧸ I₁
  let K₁ := FractionRing A₁
  let toK₁ : R →+* K₁ := (algebraMap A₁ K₁).comp (Ideal.Quotient.mk I₁)
  let W : Submodule K₁ (Fin n → K₁) :=
    Submodule.span K₁ { v | ∃ g ∈ I₁, v = fun m => toK₁ (MvPolynomial.pderiv m g) }
  let rows : Fin c → W := fun i =>
    ⟨fun m => toK₁ (MvPolynomial.pderiv m (f i)),
      Submodule.subset_span ⟨f i, hf i, rfl⟩⟩
  have hdep : ¬ LinearIndependent K₁ rows := by
    intro hind
    have hle := hind.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    exact not_lt_of_ge hle hrank
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨a, ha_sum, i₀, hi₀⟩ := hdep
  let M : Matrix (Fin c) (Fin c) K₁ :=
    Matrix.of fun i j => toK₁ (MvPolynomial.pderiv (σ j) (f i))
  have hM_mul : M.vecMul a = 0 := by
    funext j
    simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
    have h0 := congrArg (fun w : W => w.1 (σ j)) ha_sum
    simpa [rows] using h0
  have hdet0 : M.det = 0 := by
    by_contra hne
    have h1 : (M.vecMul a) = 0 → a = 0 := by
      intro h
      have hmul : M.adjugate.vecMul (M.vecMul a) = 0 := by rw [h, Matrix.zero_vecMul]
      rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at hmul
      funext i
      have hi := congrFun hmul i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hne
    exact hi₀ (congrFun (h1 hM_mul) i₀)
  have hmap_det : toK₁ (jacobianMinor f σ) = M.det := by
    simp only [jacobianMinor, M, RingHom.map_det]
    rfl
  rw [hdet0] at hmap_det
  have hmk : Ideal.Quotient.mk I₁ (jacobianMinor f σ) = 0 :=
    (IsFractionRing.injective A₁ K₁) (by simpa [toK₁] using hmap_det)
  exact (Ideal.Quotient.eq_zero_iff_mem).mp hmk

/-! ### Section 4: Kähler Bézoutian + Trace (Zero Tensor Products!) -/

lemma mvpoly_telescope {S : Type*} [CommRing S] {c : ℕ} (F : MvPolynomial (Fin c) S) :
    ∃ g : Fin c → MvPolynomial (Fin c) (MvPolynomial (Fin c) S),
      MvPolynomial.map (C : S →+* MvPolynomial (Fin c) S) F - C F =
        ∑ j : Fin c, g j * (X j - C (X j)) ∧
      ∀ j : Fin c, MvPolynomial.aeval (X : Fin c → MvPolynomial (Fin c) S) (g j) =
        MvPolynomial.pderiv j F := by
  induction F using MvPolynomial.induction_on with
  | C s =>
    refine ⟨fun _ => 0, by simp, fun j => by simp⟩
  | add p q hp hq =>
    obtain ⟨gp, hgp_eq, hgp_der⟩ := hp
    obtain ⟨gq, hgq_eq, hgq_der⟩ := hq
    refine ⟨fun j => gp j + gq j, ?_, ?_⟩
    · simp only [map_add, add_mul, Finset.sum_add_distrib]
      rw [← hgp_eq, ← hgq_eq]; ring
    · intro j; simp [map_add, hgp_der j, hgq_der j]
  | mul_X p k hp =>
    obtain ⟨gp, hgp_eq, hgp_der⟩ := hp
    refine ⟨fun j => gp j * X k + if j = k then C p else 0, ?_, ?_⟩
    · simp only [map_mul, map_X, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsum : (∑ j : Fin c, gp j * X k * (X j - C (X j))) =
          (∑ j : Fin c, gp j * (X j - C (X j))) * X k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum, ← hgp_eq]; ring
    · intro j
      simp only [map_add, map_mul, aeval_X, hgp_der j, pderiv_mul, pderiv_X]
      split_ifs with h
      · subst h; simp [mul_comm]
      · simp [Pi.single_eq_of_ne (Ne.symm h)]

lemma sum_basis_mul_traceDual {L K : Type*} [Field L] [Field K] [Algebra L K]
    [FiniteDimensional L K] [Algebra.IsSeparable L K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι L K) :
    (∑ j : ι, b j * b.traceDual j) = 1 := by
  have hsub : (∑ j : ι, b j * b.traceDual j) - 1 = 0 := by
    rw [← b.traceDual.sum_repr ((∑ j : ι, b j * b.traceDual j) - 1)]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hcoeff : b.traceDual.repr ((∑ j : ι, b j * b.traceDual j) - 1) k = 0 := by
      rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, mul_comm, mul_sub, mul_one,
        map_sub, sub_eq_zero, Finset.mul_sum, map_sum]
      have hterm : ∀ j : ι,
          Algebra.trace L K (b k * (b j * b.traceDual j)) = b.repr (b k * b j) j := by
        intro j
        have hrep := b.sum_repr (b k * b j)
        conv_lhs => rw [← mul_assoc, ← hrep]
        rw [Finset.sum_mul, map_sum]
        simp only [Algebra.smul_mul_assoc, map_smul, smul_eq_mul,
          Module.Basis.trace_mul_traceDual, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hterm]
      have htr := Algebra.trace_eq_matrix_trace b (b k)
      rw [htr, Matrix.trace]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    rw [hcoeff, zero_smul]
  exact sub_eq_zero.mp hsub

lemma finiteDimensional_fractionRing_of_finite {S A : Type*} [CommRing S] [IsDomain S]
    [CommRing A] [IsDomain A] [Algebra S A]
    (hfin : Module.Finite S A)
    [Algebra (FractionRing S) (FractionRing A)]
    [IsScalarTower S (FractionRing S) (FractionRing A)]
    [IsScalarTower S A (FractionRing A)] :
    FiniteDimensional (FractionRing S) (FractionRing A) := by
  classical
  have : Algebra.IsIntegral S A := Algebra.IsIntegral.of_finite S A
  obtain ⟨t, ht⟩ := hfin.fg_top
  refine Module.Finite.of_fg_top ⟨t.image (algebraMap A (FractionRing A)), ?_⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hnz : ∃ s : S, s ≠ 0 ∧ ∃ c : A, b * c = algebraMap S A s := by
    obtain ⟨p, hp_mon, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := S) b
    obtain ⟨q, hq0, hqe⟩ : ∃ q : Polynomial S, q ≠ 0 ∧ Polynomial.aeval b q = 0 :=
      ⟨p, hp_mon.ne_zero, hp_eval⟩
    induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
    | _ k ih =>
      by_cases h0 : q.coeff 0 = 0
      · obtain ⟨q', hqq'⟩ := Polynomial.X_dvd_iff.mpr h0
        have hq'0 : q' ≠ 0 := by intro h; apply hq0; rw [hqq', h, mul_zero]
        have hq'e : Polynomial.aeval b q' = 0 := by
          have := hqe
          rw [hqq', map_mul, Polynomial.aeval_X] at this
          exact (mul_eq_zero.mp this).resolve_left hb0
        have hdeg : q'.natDegree < k := by
          rw [← hn, hqq', Polynomial.natDegree_X_mul hq'0]; omega
        exact ih q'.natDegree hdeg q' hq'0 hq'e rfl
      · refine ⟨-(q.coeff 0), neg_ne_zero.mpr h0, Polynomial.aeval b q.divX, ?_⟩
        have hq_eq : Polynomial.C (q.coeff 0) + Polynomial.X * q.divX = q := by
          rw [add_comm, mul_comm]; exact Polynomial.divX_mul_X_add q
        have h1 := congrArg (Polynomial.aeval b) hq_eq
        rw [hqe, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at h1
        rw [map_neg]
        exact eq_neg_of_add_eq_zero_right h1
  obtain ⟨s, hs0, c, hbc⟩ := hnz
  have hsL : algebraMap S (FractionRing S) s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S (FractionRing S))).mpr hs0
  have hbK : algebraMap A (FractionRing A) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hb0
  have hz_eq : algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b =
      (algebraMap S (FractionRing S) s)⁻¹ • algebraMap A (FractionRing A) (a * c) := by
    have hmul : algebraMap (FractionRing S) (FractionRing A) (algebraMap S (FractionRing S) s) *
        (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b) =
        algebraMap A (FractionRing A) (a * c) := by
      rw [← IsScalarTower.algebraMap_apply S (FractionRing S) (FractionRing A) s,
        IsScalarTower.algebraMap_apply S A (FractionRing A) s, ← hbc, map_mul, map_mul]
      field_simp [hbK]
    rw [Algebra.smul_def, ← hmul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hsL, map_one, one_mul]
  rw [hz_eq]
  refine Submodule.smul_mem _ _ ?_
  have hac : a * c ∈ Submodule.span S (t : Set A) := ht.symm ▸ trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hac
  · intro x hx
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
  · rw [map_zero]; exact zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro r x _ hx
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply S A (FractionRing A) r,
      IsScalarTower.algebraMap_apply S (FractionRing S) (FractionRing A) r, ← Algebra.smul_def]
    exact Submodule.smul_mem _ (algebraMap S (FractionRing S) r) hx

noncomputable def mapLinearCoeff {S A : Type*} [CommRing S] [CommRing A] [Algebra S A] {c : ℕ}
    (tau : A →ₗ[S] S) : MvPolynomial (Fin c) A →ₗ[S] MvPolynomial (Fin c) S where
  toFun u := ∑ s ∈ u.support, monomial s (tau (u.coeff s))
  map_add' u v := by
    have hsum : ∀ (w : MvPolynomial (Fin c) A) (T : Finset (Fin c →₀ ℕ)), w.support ⊆ T →
        (∑ s ∈ w.support, monomial s (tau (w.coeff s))) =
          ∑ s ∈ T, monomial s (tau (w.coeff s)) := by
      intro w T hT
      refine Finset.sum_subset hT fun s _ hs => ?_
      rw [MvPolynomial.notMem_support_iff.mp hs, map_zero, map_zero]
    rw [hsum (u + v) (u.support ∪ v.support) MvPolynomial.support_add,
      hsum u (u.support ∪ v.support) Finset.subset_union_left,
      hsum v (u.support ∪ v.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.coeff_add, map_add, map_add]
  map_smul' r u := by
    have hsub : (r • u).support ⊆ u.support := by
      intro s hs
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul] at hs
      exact MvPolynomial.mem_support_iff.mpr fun h0 => hs (by simp [h0])
    have h1 : (∑ s ∈ (r • u).support, monomial s (tau ((r • u).coeff s))) =
        ∑ s ∈ u.support, monomial s (tau ((r • u).coeff s)) := by
      refine Finset.sum_subset hsub fun s _ hs => ?_
      rw [MvPolynomial.notMem_support_iff.mp hs, map_zero, map_zero]
    rw [RingHom.id_apply, h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.coeff_smul, map_smul, smul_eq_mul]
    ext t
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
      smul_eq_mul]
    split_ifs <;> ring

lemma mapLinearCoeff_coeff {S A : Type*} [CommRing S] [CommRing A] [Algebra S A] {c : ℕ}
    (tau : A →ₗ[S] S) (u : MvPolynomial (Fin c) A) (s : Fin c →₀ ℕ) :
    (mapLinearCoeff tau u).coeff s = tau (u.coeff s) := by
  classical
  change (∑ t ∈ u.support, monomial t (tau (u.coeff t))).coeff s = tau (u.coeff s)
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hs : s ∈ u.support
  · rw [Finset.sum_eq_single s]
    · rw [if_pos rfl]
    · intro t _ hts; rw [if_neg hts]
    · intro h; exact absurd hs h
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hs, map_zero]
    intro t ht; rw [if_neg (fun (h : t = s) => hs (h ▸ ht))]

lemma mapLinearCoeff_mul_map {S A : Type*} [CommRing S] [CommRing A] [Algebra S A] {c : ℕ}
    (tau : A →ₗ[S] S) (u : MvPolynomial (Fin c) A) (q : MvPolynomial (Fin c) S) :
    mapLinearCoeff tau (u * MvPolynomial.map (algebraMap S A) q) = mapLinearCoeff tau u * q := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial t r =>
    ext s
    rw [mapLinearCoeff_coeff, MvPolynomial.map_monomial, MvPolynomial.coeff_mul_monomial',
      MvPolynomial.coeff_mul_monomial']
    split_ifs with h
    · rw [mul_comm (u.coeff _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm,
        mapLinearCoeff_coeff]
    · exact map_zero tau
  | add q₁ q₂ hq₁ hq₂ =>
    simp only [map_add, mul_add, hq₁, hq₂]

noncomputable def traceEval {L K : Type*} [Field L] [Field K] [Algebra L K] {c : ℕ}
    (xK : Fin c → K) (u : MvPolynomial (Fin c) K) (a : K) : K :=
  ∑ s ∈ u.support, algebraMap L K (Algebra.trace L K (u.coeff s * a)) * (∏ j : Fin c, xK j ^ s j)

lemma traceEval_eq_sum {L K : Type*} [Field L] [Field K] [Algebra L K] {c : ℕ}
    (xK : Fin c → K) (u : MvPolynomial (Fin c) K) (S : Finset (Fin c →₀ ℕ))
    (hS : u.support ⊆ S) (a : K) :
    traceEval (L := L) xK u a =
      ∑ s ∈ S, algebraMap L K (Algebra.trace L K (u.coeff s * a)) * (∏ j : Fin c, xK j ^ s j) := by
  refine Finset.sum_subset hS fun s _ hs => ?_
  rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul, map_zero, map_zero, zero_mul]

lemma traceEval_add {L K : Type*} [Field L] [Field K] [Algebra L K] {c : ℕ}
    (xK : Fin c → K) (u v : MvPolynomial (Fin c) K) (a : K) :
    traceEval (L := L) xK (u + v) a = traceEval (L := L) xK u a + traceEval (L := L) xK v a := by
  classical
  rw [traceEval_eq_sum xK (u + v) (u.support ∪ v.support) MvPolynomial.support_add,
    traceEval_eq_sum xK u (u.support ∪ v.support) Finset.subset_union_left,
    traceEval_eq_sum xK v (u.support ∪ v.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MvPolynomial.coeff_add, add_mul, map_add, map_add, add_mul]

lemma traceEval_sub {L K : Type*} [Field L] [Field K] [Algebra L K] {c : ℕ}
    (xK : Fin c → K) (u v : MvPolynomial (Fin c) K) (a : K) :
    traceEval (L := L) xK (u - v) a = traceEval (L := L) xK u a - traceEval (L := L) xK v a := by
  have := traceEval_add (L := L) xK (u - v) v a
  rw [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm

lemma traceEval_zero {L K : Type*} [Field L] [Field K] [Algebra L K] {c : ℕ}
    (xK : Fin c → K) (a : K) : traceEval (L := L) xK 0 a = 0 := by
  simp [traceEval]

lemma traceEval_sum {L K α : Type*} [Field L] [Field K] [Algebra L K] {c : ℕ}
    (xK : Fin c → K) (s : Finset α) (f : α → MvPolynomial (Fin c) K) (a : K) :
    traceEval (L := L) xK (∑ i ∈ s, f i) a = ∑ i ∈ s, traceEval (L := L) xK (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [traceEval_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, traceEval_add, ih, Finset.sum_insert hi]

lemma traceEval_monomial_mul {L K : Type*} [Field L] [Field K] [Algebra L K] {c : ℕ}
    (xK : Fin c → K) (u : MvPolynomial (Fin c) K) (t : Fin c →₀ ℕ) (r : L) (a : K) :
    traceEval (L := L) xK (u * monomial t (algebraMap L K r)) a =
      traceEval (L := L) xK u a * (algebraMap L K r * ∏ j : Fin c, xK j ^ t j) := by
  classical
  have hsupp : (u * monomial t (algebraMap L K r)).support ⊆ u.support.image (· + t) := by
    intro s hs
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_monomial'] at hs
    split_ifs at hs with h
    · exact Finset.mem_image.mpr ⟨s - t, MvPolynomial.mem_support_iff.mpr (by
        intro h0; exact hs (by simp [h0])), tsub_add_cancel_of_le h⟩
    · exact absurd rfl hs
  rw [traceEval_eq_sum xK _ _ hsupp, Finset.sum_image (fun x _ y _ h => add_right_cancel h),
    traceEval, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MvPolynomial.coeff_mul_monomial, mul_comm (u.coeff s), mul_assoc,
    ← Algebra.smul_def r (u.coeff s * a), map_smul, smul_eq_mul, map_mul]
  have hpow : (∏ j : Fin c, xK j ^ (s + t) j) =
      (∏ j : Fin c, xK j ^ s j) * (∏ j : Fin c, xK j ^ t j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => by simp [pow_add]
  rw [hpow]; ring

lemma traceEval_mul_X {L K : Type*} [Field L] [Field K] [Algebra L K] {c : ℕ}
    (xK : Fin c → K) (u : MvPolynomial (Fin c) K) (k : Fin c) (a : K) :
    traceEval (L := L) xK (u * X k) a = traceEval (L := L) xK u a * xK k := by
  have hX : (X k : MvPolynomial (Fin c) K) = monomial (Finsupp.single k 1) (algebraMap L K 1) := by
    rw [map_one]; rfl
  rw [hX, traceEval_monomial_mul, map_one, one_mul]
  congr 1
  simp [Finsupp.single_apply]

lemma traceEval_mul_C {L K : Type*} [Field L] [Field K] [Algebra L K] {c : ℕ}
    (xK : Fin c → K) (u : MvPolynomial (Fin c) K) (w a : K) :
    traceEval (L := L) xK (u * C w) a = traceEval (L := L) xK u (w * a) := by
  have hsupp : (u * C w).support ⊆ u.support := by
    intro s hs
    rw [MvPolynomial.mem_support_iff, mul_comm, MvPolynomial.coeff_C_mul] at hs
    exact MvPolynomial.mem_support_iff.mpr fun h0 => hs (by simp [h0])
  rw [traceEval_eq_sum xK (u * C w) u.support hsupp, traceEval]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_comm u (C w), MvPolynomial.coeff_C_mul]
  congr 1; congr 1; congr 1; ring

lemma traceEval_sum_traceDual {L K : Type*} [Field L] [Field K] [Algebra L K]
    [FiniteDimensional L K] [Algebra.IsSeparable L K] {c : ℕ}
    (xK : Fin c → K) (u : MvPolynomial (Fin c) K) :
    let b := Module.finBasis L K
    (∑ j, traceEval (L := L) xK u (b j) * b.traceDual j) = MvPolynomial.aeval xK u := by
  intro b
  have h1 : (∑ j, traceEval (L := L) xK u (b j) * b.traceDual j) =
      ∑ s ∈ u.support, u.coeff s * (∏ j : Fin c, xK j ^ s j) := by
    simp only [traceEval, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hrepr := b.traceDual.sum_repr (u.coeff s)
    have hcoeff : ∀ j, (b.traceDual.repr (u.coeff s) j) • b.traceDual j =
        algebraMap L K (Algebra.trace L K (u.coeff s * b j)) * b.traceDual j := by
      intro j
      rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, Algebra.smul_def]
    calc ∑ j, algebraMap L K (Algebra.trace L K (u.coeff s * b j)) *
          (∏ k : Fin c, xK k ^ s k) * b.traceDual j
        = (∑ j, algebraMap L K (Algebra.trace L K (u.coeff s * b j)) * b.traceDual j) *
          (∏ k : Fin c, xK k ^ s k) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = u.coeff s * (∏ k : Fin c, xK k ^ s k) := by
          congr 1; simp_rw [← hcoeff]; exact hrepr
  rw [h1]
  conv_rhs => rw [u.as_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

lemma kahler_dy_sub_E_mem_J₁ {K' : Type*} [Field K'] {c d : ℕ}
    {A₁ : Type*} [CommRing A₁] [IsDomain A₁] [Algebra (MvPolynomial (Fin d) K') A₁]
    (J₁ : Ideal (MvPolynomial (Fin c) (MvPolynomial (Fin d) K')))
    (mk₁ : MvPolynomial (Fin c) (MvPolynomial (Fin d) K') →ₐ[MvPolynomial (Fin d) K'] A₁)
    (hmk_surj : Function.Surjective mk₁)
    (hmk_ker : ∀ p, mk₁ p = 0 ↔ p ∈ J₁)
    [Algebra (FractionRing (MvPolynomial (Fin d) K')) (FractionRing A₁)]
    [IsScalarTower (MvPolynomial (Fin d) K') (FractionRing (MvPolynomial (Fin d) K'))
      (FractionRing A₁)]
    [IsScalarTower (MvPolynomial (Fin d) K') A₁ (FractionRing A₁)]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin d) K')) (FractionRing A₁)]
    [Algebra.IsSeparable (FractionRing (MvPolynomial (Fin d) K')) (FractionRing A₁)]
    (tau : A₁ →ₗ[MvPolynomial (Fin d) K'] MvPolynomial (Fin d) K')
    (htau_spec : ∀ a, algebraMap (MvPolynomial (Fin d) K')
        (FractionRing (MvPolynomial (Fin d) K')) (tau a) =
      Algebra.trace (FractionRing (MvPolynomial (Fin d) K')) (FractionRing A₁)
        (algebraMap A₁ (FractionRing A₁) a))
    (F : Fin c → MvPolynomial (Fin c) (MvPolynomial (Fin d) K'))
    (hF₁ : ∀ i, F i ∈ J₁)
    (G : Matrix (Fin c) (Fin c) (MvPolynomial (Fin c)
      (MvPolynomial (Fin c) (MvPolynomial (Fin d) K'))))
    (e : MvPolynomial (Fin c) (MvPolynomial (Fin c) (MvPolynomial (Fin d) K')))
    (Dy : MvPolynomial (Fin c) (MvPolynomial (Fin d) K'))
    (he_eval : MvPolynomial.aeval (X : Fin c → MvPolynomial (Fin c) (MvPolynomial (Fin d) K')) e =
      Dy)
    (he₁_ann : ∀ k : Fin c,
      MvPolynomial.map mk₁.toRingHom e * (X k - C (mk₁ (X k))) =
        ∑ i : Fin c, MvPolynomial.map mk₁.toRingHom (G.adjugate k i) *
          MvPolynomial.map (algebraMap (MvPolynomial (Fin d) K') A₁) (F i)) :
    Dy - mapLinearCoeff tau (MvPolynomial.map mk₁.toRingHom e) ∈ J₁ := by
  classical
  let S' := MvPolynomial (Fin d) K'
  let By := MvPolynomial (Fin c) S'
  let L' := FractionRing S'
  let K₁ := FractionRing A₁
  let ι₁ : A₁ →+* K₁ := algebraMap A₁ K₁
  let e₁ : MvPolynomial (Fin c) A₁ := MvPolynomial.map mk₁.toRingHom e
  let E : By := mapLinearCoeff tau e₁
  let eK : MvPolynomial (Fin c) K₁ := MvPolynomial.map ι₁ e₁
  let xK : Fin c → K₁ := fun j => ι₁ (mk₁ (X j))
  have hT_mul_map : ∀ (u : MvPolynomial (Fin c) K₁) (q : By) (a : K₁),
      traceEval (L := L') xK (u * MvPolynomial.map (algebraMap S' K₁) q) a =
        traceEval (L := L') xK u a * ι₁ (mk₁ q) := by
    intro u q a
    induction q using MvPolynomial.induction_on' with
    | monomial t s =>
      rw [MvPolynomial.map_monomial, IsScalarTower.algebraMap_apply S' L' K₁ s,
        traceEval_monomial_mul]
      congr 1
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        map_mul, map_mul, map_prod, map_prod]
      have hCs : ι₁ (mk₁ (C s)) = algebraMap L' K₁ (algebraMap S' L' s) := by
        rw [← IsScalarTower.algebraMap_apply S' L' K₁ s, IsScalarTower.algebraMap_apply S' A₁ K₁ s]
        exact congrArg ι₁ (mk₁.commutes s)
      rw [hCs]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by simp [xK]
    | add q₁ q₂ hq₁ hq₂ =>
      rw [map_add, mul_add, traceEval_add, hq₁, hq₂, map_add, map_add, mul_add]
  have heK_xK : ∀ (k : Fin c) (a : K₁),
      traceEval (L := L') xK eK a * xK k = traceEval (L := L') xK eK (xK k * a) := by
    intro k a
    have h := congrArg (MvPolynomial.map ι₁) (he₁_ann k)
    simp only [map_mul, map_sub, map_X, map_C, map_sum, MvPolynomial.map_map] at h
    have hcomp : ι₁.comp (algebraMap S' A₁) = algebraMap S' K₁ :=
      RingHom.ext fun s => (IsScalarTower.algebraMap_apply S' A₁ K₁ s).symm
    rw [hcomp] at h
    have hT0 := congrArg (fun u => traceEval (L := L') xK u a) h
    rw [mul_sub, traceEval_sub, traceEval_mul_X, traceEval_mul_C, traceEval_sum] at hT0
    have hrhs : (∑ i : Fin c,
        traceEval (L := L') xK (MvPolynomial.map (ι₁.comp mk₁.toRingHom) (G.adjugate k i) *
          MvPolynomial.map (algebraMap S' K₁) (F i)) a) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hT_mul_map, (hmk_ker (F i)).mpr (hF₁ i), map_zero, mul_zero]
    rw [hrhs] at hT0
    have heK_eq : MvPolynomial.map (ι₁.comp mk₁.toRingHom) e = eK :=
      (MvPolynomial.map_map mk₁.toRingHom ι₁ e).symm
    rw [heK_eq] at hT0
    exact sub_eq_zero.mp hT0
  have heK_A₁ : ∀ (y : A₁) (a : K₁),
      traceEval (L := L') xK eK a * ι₁ y = traceEval (L := L') xK eK (ι₁ y * a) := by
    intro y a
    obtain ⟨p, rfl⟩ := hmk_surj y
    induction p using MvPolynomial.induction_on generalizing a with
    | C s =>
      have hCs : ι₁ (mk₁ (C s)) = algebraMap L' K₁ (algebraMap S' L' s) := by
        rw [← IsScalarTower.algebraMap_apply S' L' K₁ s, IsScalarTower.algebraMap_apply S' A₁ K₁ s]
        exact congrArg ι₁ (mk₁.commutes s)
      rw [hCs, ← traceEval_mul_C]
      have h1 : (C (algebraMap L' K₁ (algebraMap S' L' s)) : MvPolynomial (Fin c) K₁) =
          monomial 0 (algebraMap L' K₁ (algebraMap S' L' s)) := rfl
      rw [h1, traceEval_monomial_mul]
      simp
    | add p q hp hq =>
      simp only [map_add, mul_add, add_mul, hp, hq]
      have hadd_a : ∀ u a₁ a₂,
          traceEval (L := L') xK u (a₁ + a₂) =
            traceEval (L := L') xK u a₁ + traceEval (L := L') xK u a₂ := by
        intro u a₁ a₂
        simp only [traceEval, mul_add, map_add, add_mul, Finset.sum_add_distrib]
      rw [hadd_a]
    | mul_X p k hp =>
      simp only [map_mul]
      change traceEval (L := L') xK eK a * (ι₁ (mk₁ p) * xK k) =
        traceEval (L := L') xK eK (ι₁ (mk₁ p) * xK k * a)
      rw [← mul_assoc, hp a, heK_xK k, ← mul_assoc, mul_comm (xK k)]
  have heK_K₁ : ∀ (w : K₁), traceEval (L := L') xK eK w = w * traceEval (L := L') xK eK 1 := by
    intro w
    obtain ⟨y, z, hz, rfl⟩ := IsFractionRing.div_surjective (A := A₁) w
    have hz0 : ι₁ z ≠ 0 :=
      (map_ne_zero_iff ι₁ (IsFractionRing.injective A₁ K₁)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp hz)
    change traceEval (L := L') xK eK (ι₁ y / ι₁ z) =
      (ι₁ y / ι₁ z) * traceEval (L := L') xK eK 1
    have hspec : ι₁ z * (ι₁ y / ι₁ z) = ι₁ y := mul_div_cancel₀ _ hz0
    have h1 : traceEval (L := L') xK eK (ι₁ y / ι₁ z) * ι₁ z =
        traceEval (L := L') xK eK 1 * ι₁ y := by
      calc traceEval (L := L') xK eK (ι₁ y / ι₁ z) * ι₁ z
          = traceEval (L := L') xK eK (ι₁ z * (ι₁ y / ι₁ z)) := heK_A₁ z _
        _ = traceEval (L := L') xK eK (ι₁ y) := by rw [hspec]
        _ = traceEval (L := L') xK eK 1 * ι₁ y := by simpa [mul_one] using (heK_A₁ y 1).symm
    have h3 : (traceEval (L := L') xK eK (ι₁ y / ι₁ z) -
        (ι₁ y / ι₁ z) * traceEval (L := L') xK eK 1) * ι₁ z = 0 := by
      rw [sub_mul, h1, mul_comm (ι₁ y / ι₁ z), mul_assoc, div_mul_cancel₀ _ hz0, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hz0)
  have hTeK1 : traceEval (L := L') xK eK 1 = ι₁ (mk₁ E) := by
    have hE_as : E = ∑ s ∈ E.support, monomial s (E.coeff s) := E.as_sum
    have hsupp : eK.support ⊆ e₁.support := by
      intro s hs
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hs
      exact MvPolynomial.mem_support_iff.mpr fun h0 => hs (by simp [h0])
    have hE_supp : E.support ⊆ e₁.support := by
      intro s hs
      rw [MvPolynomial.mem_support_iff, mapLinearCoeff_coeff] at hs
      exact MvPolynomial.mem_support_iff.mpr fun h0 => hs (by simp [h0])
    rw [traceEval_eq_sum xK eK e₁.support hsupp]
    conv_rhs =>
      rw [hE_as, map_sum, map_sum,
        Finset.sum_subset hE_supp (fun s _ hs => by
          rw [MvPolynomial.notMem_support_iff.mp hs, map_zero, map_zero, map_zero])]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.coeff_map, mul_one, ← htau_spec, ← IsScalarTower.algebraMap_apply S' L' K₁,
      mapLinearCoeff_coeff, MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_mul, map_prod, map_prod]
    have hCs : algebraMap S' K₁ (tau (e₁.coeff s)) = ι₁ (mk₁ (C (tau (e₁.coeff s)))) := by
      rw [IsScalarTower.algebraMap_apply S' A₁ K₁]
      exact (congrArg ι₁ (mk₁.commutes _)).symm
    rw [hCs]
    congr 1
    refine Finset.prod_congr rfl fun j _ => by simp [xK]
  let b := Module.finBasis L' K₁
  have hsum_ev : (∑ j, traceEval (L := L') xK eK (b j) * b.traceDual j) = ι₁ (mk₁ Dy) := by
    rw [traceEval_sum_traceDual xK eK, ← he_eval]
    change MvPolynomial.aeval xK (MvPolynomial.map ι₁ (MvPolynomial.map mk₁.toRingHom e)) = _
    rw [MvPolynomial.map_map]
    have hev_map : ∀ u : MvPolynomial (Fin c) By,
        MvPolynomial.aeval xK (MvPolynomial.map (ι₁.comp mk₁.toRingHom) u) =
          ι₁ (mk₁ (MvPolynomial.aeval X u)) := by
      intro u
      induction u using MvPolynomial.induction_on with
      | C p => rw [MvPolynomial.map_C, aeval_C, aeval_C]; rfl
      | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, map_add]
      | mul_X p k hp =>
        rw [map_mul, map_mul, MvPolynomial.map_X, aeval_X, hp, map_mul, aeval_X, map_mul, map_mul]
    exact hev_map e
  have heq_K₁ : ι₁ (mk₁ Dy) = ι₁ (mk₁ E) := by
    rw [← hsum_ev, ← hTeK1]
    have hrewrite : (∑ j, traceEval (L := L') xK eK (b j) * b.traceDual j) =
        ∑ j, b j * traceEval (L := L') xK eK 1 * b.traceDual j :=
      Finset.sum_congr rfl fun j _ => by rw [heK_K₁ (b j)]
    rw [hrewrite]
    calc ∑ j, b j * traceEval (L := L') xK eK 1 * b.traceDual j
        = traceEval (L := L') xK eK 1 * ∑ j, b j * b.traceDual j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = traceEval (L := L') xK eK 1 * 1 := by rw [sum_basis_mul_traceDual b]
      _ = traceEval (L := L') xK eK 1 := mul_one _
  have heq_A₁ : mk₁ Dy = mk₁ E := IsFractionRing.injective A₁ K₁ heq_K₁
  exact (hmk_ker (Dy - E)).mp (by rw [map_sub, heq_A₁, sub_self])

lemma kahler_bezoutian_mem_sup_aux {K' : Type*} [Field K'] {c d : ℕ}
    {A₁ : Type*} [CommRing A₁] [IsDomain A₁] [Algebra (MvPolynomial (Fin d) K') A₁]
    (J₁ J₂ : Ideal (MvPolynomial (Fin c) (MvPolynomial (Fin d) K')))
    [J₂.IsPrime]
    (mk₁ : MvPolynomial (Fin c) (MvPolynomial (Fin d) K') →ₐ[MvPolynomial (Fin d) K'] A₁)
    (hmk_surj : Function.Surjective mk₁)
    (hmk_ker : ∀ p, mk₁ p = 0 ↔ p ∈ J₁)
    (hnotle : ¬ (J₁ ≤ J₂))
    (hfin : Module.Finite (MvPolynomial (Fin d) K') A₁)
    (hinjS : Function.Injective (algebraMap (MvPolynomial (Fin d) K') A₁))
    [Algebra (FractionRing (MvPolynomial (Fin d) K')) (FractionRing A₁)]
    [IsScalarTower (MvPolynomial (Fin d) K') (FractionRing (MvPolynomial (Fin d) K'))
      (FractionRing A₁)]
    [IsScalarTower (MvPolynomial (Fin d) K') A₁ (FractionRing A₁)]
    [Algebra.IsSeparable (FractionRing (MvPolynomial (Fin d) K')) (FractionRing A₁)]
    (F : Fin c → MvPolynomial (Fin c) (MvPolynomial (Fin d) K'))
    (hF : ∀ i, F i ∈ J₁ ⊓ J₂) :
    Matrix.det (Matrix.of fun i j : Fin c => MvPolynomial.pderiv j (F i)) ∈ J₁ ⊔ J₂ := by
  classical
  have hfinLK : FiniteDimensional (FractionRing (MvPolynomial (Fin d) K')) (FractionRing A₁) :=
    finiteDimensional_fractionRing_of_finite hfin
  let S' := MvPolynomial (Fin d) K'
  let By := MvPolynomial (Fin c) S'
  let L' := FractionRing S'
  let K₁ := FractionRing A₁
  let ι₁ : A₁ →+* K₁ := algebraMap A₁ K₁
  have : IsIntegrallyClosed S' := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have : FaithfulSMul S' A₁ := (faithfulSMul_iff_algebraMap_injective S' A₁).mpr hinjS
  have : Algebra.IsIntegral S' A₁ := Algebra.IsIntegral.of_finite S' A₁
  have : Algebra.IsAlgebraic L' K₁ := Algebra.IsAlgebraic.of_finite L' K₁
  have htrace_mem : ∀ a : A₁, ∃ s : S', algebraMap S' L' s = Algebra.trace L' K₁ (ι₁ a) := by
    intro a
    have hint : IsIntegral S' (ι₁ a) :=
      (Algebra.IsIntegral.isIntegral a).algebraMap
    have htr_int : IsIntegral S' (Algebra.trace L' K₁ (ι₁ a)) :=
      Algebra.isIntegral_trace hint
    exact IsIntegrallyClosed.isIntegral_iff.mp htr_int
  let tauFun : A₁ → S' := fun a => (htrace_mem a).choose
  have htau_spec : ∀ a : A₁, algebraMap S' L' (tauFun a) = Algebra.trace L' K₁ (ι₁ a) :=
    fun a => (htrace_mem a).choose_spec
  let tau : A₁ →ₗ[S'] S' :=
    { toFun := tauFun
      map_add' := fun a b => (IsFractionRing.injective S' L') (by
        simp [htau_spec, map_add])
      map_smul' := fun s a => (IsFractionRing.injective S' L') (by
        simp only [htau_spec, RingHom.id_apply, smul_eq_mul, map_mul]
        have hsm : ι₁ (s • a) = algebraMap S' L' s • ι₁ a := by
          rw [Algebra.smul_def s a, map_mul, Algebra.smul_def,
            ← IsScalarTower.algebraMap_apply S' A₁ K₁ s,
            IsScalarTower.algebraMap_apply S' L' K₁ s]
        rw [hsm, map_smul, smul_eq_mul]) }
  have htel : ∀ i : Fin c, ∃ g : Fin c → MvPolynomial (Fin c) By,
      MvPolynomial.map (C : S' →+* By) (F i) - C (F i) =
        ∑ j : Fin c, g j * (X j - C (X j)) ∧
      ∀ j : Fin c, MvPolynomial.aeval (X : Fin c → By) (g j) = MvPolynomial.pderiv j (F i) :=
    fun i => mvpoly_telescope (F i)
  let G : Matrix (Fin c) (Fin c) (MvPolynomial (Fin c) By) :=
    Matrix.of fun i j => (htel i).choose j
  have hG_eq : ∀ i : Fin c,
      MvPolynomial.map (C : S' →+* By) (F i) - C (F i) =
        ∑ j : Fin c, G i j * (X j - C (X j)) :=
    fun i => (htel i).choose_spec.1
  have hG_der : ∀ i j : Fin c,
      MvPolynomial.aeval (X : Fin c → By) (G i j) = MvPolynomial.pderiv j (F i) :=
    fun i j => (htel i).choose_spec.2 j
  let e : MvPolynomial (Fin c) By := G.det
  let Dy : By := Matrix.det (Matrix.of fun i j : Fin c => MvPolynomial.pderiv j (F i))
  have he_eval : MvPolynomial.aeval (X : Fin c → By) e = Dy := by
    have hdet := RingHom.map_det (MvPolynomial.aeval (X : Fin c → By)).toRingHom G
    change (MvPolynomial.aeval (X : Fin c → By)).toRingHom G.det = Dy
    rw [hdet]
    congr 1; refine Matrix.ext fun i j => ?_; exact hG_der i j
  have he_ann : ∀ k : Fin c,
      e * (X k - C (X k)) =
        ∑ i : Fin c, G.adjugate k i * (MvPolynomial.map (C : S' →+* By) (F i) - C (F i)) := by
    intro k
    have hmul := Matrix.adjugate_mul G
    have hsum : ∑ i : Fin c, G.adjugate k i * (∑ j : Fin c, G i j * (X j - C (X j))) =
        ∑ j : Fin c, (∑ i : Fin c, G.adjugate k i * G i j) * (X j - C (X j)) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hG_eq]
    rw [hsum]
    have hent : ∀ j : Fin c, (∑ i : Fin c, G.adjugate k i * G i j) = if k = j then e else 0 := by
      intro j
      have := congrArg (fun M : Matrix (Fin c) (Fin c) _ => M k j) hmul
      simpa [Matrix.mul_apply, Matrix.one_apply, e] using this
    simp_rw [hent]
    simp
  have hcomp_mk : mk₁.toRingHom.comp (C : S' →+* By) = algebraMap S' A₁ :=
    RingHom.ext fun s => mk₁.commutes s
  let e₁ : MvPolynomial (Fin c) A₁ := MvPolynomial.map mk₁.toRingHom e
  have he₁_ann : ∀ k : Fin c,
      e₁ * (X k - C (mk₁ (X k))) =
        ∑ i : Fin c, MvPolynomial.map mk₁.toRingHom (G.adjugate k i) *
          MvPolynomial.map (algebraMap S' A₁) (F i) := by
    intro k
    have h := congrArg (MvPolynomial.map mk₁.toRingHom) (he_ann k)
    simp only [map_mul, map_sub, map_X, map_C, map_sum, MvPolynomial.map_map] at h
    have hFi0 : ∀ i : Fin c, mk₁ (F i) = 0 := fun i => (hmk_ker (F i)).mpr (hF i).1
    have hcomp_mk' : (↑mk₁ : By →+* A₁).comp (C : S' →+* By) = algebraMap S' A₁ := hcomp_mk
    simpa [e₁, hFi0, hcomp_mk'] using h
  let E : By := mapLinearCoeff tau e₁
  have hE_J₂ : E ∈ J₂ := by
    have hex : ∃ h₀ ∈ J₁, h₀ ∉ J₂ := by
      by_contra hall; push Not at hall; exact hnotle hall
    obtain ⟨h₀, hh₀1, hh₀2⟩ := hex
    obtain ⟨gh, hgh_eq, _⟩ := mvpoly_telescope h₀
    have hgh₁ := congrArg (MvPolynomial.map mk₁.toRingHom) hgh_eq
    have hmh0 : mk₁.toRingHom h₀ = 0 := (hmk_ker h₀).mpr hh₀1
    simp only [map_sub, map_C, map_sum, map_mul, map_X, MvPolynomial.map_map, hmh0,
      hcomp_mk, map_zero, sub_zero] at hgh₁
    have he₁_h₀ : e₁ * MvPolynomial.map (algebraMap S' A₁) h₀ =
        ∑ k : Fin c, ∑ i : Fin c,
          (MvPolynomial.map mk₁.toRingHom (gh k) *
            MvPolynomial.map mk₁.toRingHom (G.adjugate k i)) *
            MvPolynomial.map (algebraMap S' A₁) (F i) := by
      rw [hgh₁, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc e₁ * (MvPolynomial.map mk₁.toRingHom (gh k) * (X k - C (mk₁ (X k))))
          = MvPolynomial.map mk₁.toRingHom (gh k) * (e₁ * (X k - C (mk₁ (X k)))) := by ring
        _ = MvPolynomial.map mk₁.toRingHom (gh k) *
              (∑ i : Fin c, MvPolynomial.map mk₁.toRingHom (G.adjugate k i) *
                MvPolynomial.map (algebraMap S' A₁) (F i)) := by rw [he₁_ann k]
        _ = ∑ i : Fin c,
              (MvPolynomial.map mk₁.toRingHom (gh k) *
                MvPolynomial.map mk₁.toRingHom (G.adjugate k i)) *
                MvPolynomial.map (algebraMap S' A₁) (F i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hEh₀ := congrArg (mapLinearCoeff tau) he₁_h₀
    rw [mapLinearCoeff_mul_map] at hEh₀
    simp only [map_sum, mapLinearCoeff_mul_map] at hEh₀
    have hmem : E * h₀ ∈ J₂ := by
      change mapLinearCoeff tau e₁ * h₀ ∈ J₂
      rw [hEh₀]
      exact Ideal.sum_mem J₂ fun k _ => Ideal.sum_mem J₂ fun i _ =>
        Ideal.mul_mem_left J₂ _ (hF i).2
    exact (‹J₂.IsPrime›.mem_or_mem hmem).resolve_right hh₀2
  have hDy_E_J₁ : Dy - E ∈ J₁ :=
    kahler_dy_sub_E_mem_J₁ J₁ mk₁ hmk_surj hmk_ker tau htau_spec F (fun i => (hF i).1)
      G e Dy he_eval he₁_ann
  change Dy ∈ J₁ ⊔ J₂
  have hDy : Dy = (Dy - E) + E := by ring
  rw [hDy]
  exact Submodule.add_mem_sup hDy_E_J₁ hE_J₂

lemma kahler_bezoutian_mem_sup {K' : Type*} [Field K'] {c d : ℕ}
    (J₁ J₂ : Ideal (MvPolynomial (Fin c) (MvPolynomial (Fin d) K')))
    [J₁.IsPrime] [J₂.IsPrime]
    (hnotle : ¬ (J₁ ≤ J₂))
    (hfin : Module.Finite (MvPolynomial (Fin d) K')
      (MvPolynomial (Fin c) (MvPolynomial (Fin d) K') ⧸ J₁))
    (hinjS : Function.Injective
      (algebraMap (MvPolynomial (Fin d) K')
        (MvPolynomial (Fin c) (MvPolynomial (Fin d) K') ⧸ J₁)))
    [Algebra (FractionRing (MvPolynomial (Fin d) K'))
      (FractionRing (MvPolynomial (Fin c) (MvPolynomial (Fin d) K') ⧸ J₁))]
    [IsScalarTower (MvPolynomial (Fin d) K')
      (FractionRing (MvPolynomial (Fin d) K'))
      (FractionRing (MvPolynomial (Fin c) (MvPolynomial (Fin d) K') ⧸ J₁))]
    [IsScalarTower (MvPolynomial (Fin d) K')
      (MvPolynomial (Fin c) (MvPolynomial (Fin d) K') ⧸ J₁)
      (FractionRing (MvPolynomial (Fin c) (MvPolynomial (Fin d) K') ⧸ J₁))]
    [Algebra.IsSeparable
      (FractionRing (MvPolynomial (Fin d) K'))
      (FractionRing (MvPolynomial (Fin c) (MvPolynomial (Fin d) K') ⧸ J₁))]
    (F : Fin c → MvPolynomial (Fin c) (MvPolynomial (Fin d) K'))
    (hF : ∀ i, F i ∈ J₁ ⊓ J₂) :
    Matrix.det (Matrix.of fun i j : Fin c => MvPolynomial.pderiv j (F i)) ∈ J₁ ⊔ J₂ :=
  kahler_bezoutian_mem_sup_aux (A₁ := MvPolynomial (Fin c) (MvPolynomial (Fin d) K') ⧸ J₁)
    J₁ J₂ (Ideal.Quotient.mkₐ (MvPolynomial (Fin d) K') J₁)
    Ideal.Quotient.mk_surjective (fun _ => Ideal.Quotient.eq_zero_iff_mem)
    hnotle hfin hinjS F hF


abbrev PV (K : Type) [CommRing K] (n : ℕ) := MvPolynomial (Fin n × Fin n) K

def K' (K : Type) [Field K] (n : ℕ) : Type := FractionRing (PV K n)

noncomputable instance instFieldK' {K : Type} [Field K] {n : ℕ} : Field (K' K n) :=
  inferInstanceAs (Field (FractionRing (PV K n)))

noncomputable instance instAlgebraPVK' {K : Type} [Field K] {n : ℕ} :
    Algebra (PV K n) (K' K n) :=
  inferInstanceAs (Algebra (PV K n) (FractionRing (PV K n)))

noncomputable instance instIsFractionRingK' {K : Type} [Field K] {n : ℕ} :
    IsFractionRing (PV K n) (K' K n) :=
  inferInstanceAs (IsFractionRing (PV K n) (FractionRing (PV K n)))

noncomputable instance instAlgebraKK' {K : Type} [Field K] {n : ℕ} :
    Algebra K (K' K n) :=
  inferInstanceAs (Algebra K (FractionRing (PV K n)))

instance instIsScalarTowerKK' {K : Type} [Field K] {n : ℕ} :
    IsScalarTower K (PV K n) (K' K n) :=
  inferInstanceAs (IsScalarTower K (PV K n) (FractionRing (PV K n)))

noncomputable def genMat (K : Type) [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) (K' K n) :=
  Matrix.of fun m j => algebraMap (PV K n) (K' K n) (MvPolynomial.X (m, j))

lemma det_genMat_ne_zero (K : Type) [Field K] (n : ℕ) : (genMat K n).det ≠ 0 := by
  let M : Matrix (Fin n) (Fin n) (PV K n) := Matrix.of fun m j => MvPolynomial.X (m, j)
  have hmap : (genMat K n).det = algebraMap (PV K n) (K' K n) M.det := by
    simp only [genMat, M, RingHom.map_det]; rfl
  rw [hmap]
  intro h0
  have hM0 : M.det = 0 := (IsFractionRing.injective (PV K n) (K' K n)) (by simpa using h0)
  let ev : PV K n →ₐ[K] K := MvPolynomial.aeval fun p : Fin n × Fin n =>
    if p.1 = p.2 then (1 : K) else 0
  have hev : ev.toRingHom M.det = 0 := by rw [hM0, map_zero]
  rw [RingHom.map_det] at hev
  have h1 : (ev.toRingHom.mapMatrix M) = (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    simp [M, ev, Matrix.one_apply]
  rw [h1, Matrix.det_one] at hev
  exact one_ne_zero hev

noncomputable def linEquiv (K : Type) [Field K] (n : ℕ) :
    MvPolynomial (Fin n) (K' K n) ≃ₐ[K' K n] MvPolynomial (Fin n) (K' K n) :=
  let V := genMat K n
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_genMat_ne_zero K n)
  let fwd : MvPolynomial (Fin n) (K' K n) →ₐ[K' K n] MvPolynomial (Fin n) (K' K n) :=
    MvPolynomial.aeval fun m : Fin n => ∑ j : Fin n, C (V m j) * X j
  let bwd : MvPolynomial (Fin n) (K' K n) →ₐ[K' K n] MvPolynomial (Fin n) (K' K n) :=
    MvPolynomial.aeval fun j : Fin n => ∑ m : Fin n, C (V⁻¹ j m) * X m
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd, aeval_X, map_sum, map_mul, aeval_C]
      have hswap : (∑ m : Fin n, C (V⁻¹ j m) * ∑ k : Fin n, C (V m k) * X k) =
          ∑ k : Fin n, C ((V⁻¹ * V) j k) * X k := by
        simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_mul, ← map_sum]
        rfl
      change (∑ m : Fin n, C (V⁻¹ j m) * ∑ k : Fin n, C (V m k) * X k) = X j
      rw [hswap, Matrix.nonsing_inv_mul V hV]
      simp [Matrix.one_apply])
    (by
      apply MvPolynomial.algHom_ext; intro m
      simp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd, aeval_X, map_sum, map_mul, aeval_C]
      have hswap : (∑ j : Fin n, C (V m j) * ∑ k : Fin n, C (V⁻¹ j k) * X k) =
          ∑ k : Fin n, C ((V * V⁻¹) m k) * X k := by
        simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_mul, ← map_sum]
        rfl
      change (∑ j : Fin n, C (V m j) * ∑ k : Fin n, C (V⁻¹ j k) * X k) = X m
      rw [hswap, Matrix.mul_nonsing_inv V hV]
      simp [Matrix.one_apply])

lemma linEquiv_X (K : Type) [Field K] (n : ℕ) (m : Fin n) :
    linEquiv K n (X m) = ∑ j : Fin n, C (genMat K n m j) * X j := by
  simp [linEquiv]

noncomputable def mvSwap {K σ τ : Type*} [CommRing K] :
    MvPolynomial σ (MvPolynomial τ K) →+* MvPolynomial τ (MvPolynomial σ K) :=
  MvPolynomial.eval₂Hom (MvPolynomial.map (C : K →+* MvPolynomial σ K)) (fun m => C (X m))

lemma mvSwap_C {K σ τ : Type*} [CommRing K] (f : MvPolynomial τ K) :
    mvSwap (C f : MvPolynomial σ (MvPolynomial τ K)) =
      MvPolynomial.map (C : K →+* MvPolynomial σ K) f :=
  MvPolynomial.eval₂Hom_C _ _ f

lemma mvSwap_X {K σ τ : Type*} [CommRing K] (m : σ) :
    mvSwap (X m : MvPolynomial σ (MvPolynomial τ K)) = C (X m) :=
  MvPolynomial.eval₂Hom_X' _ _ m

lemma mvSwap_left_inv {K σ τ : Type*} [CommRing K] (q : MvPolynomial σ (MvPolynomial τ K)) :
    mvSwap (mvSwap q) = q := by
  induction q using MvPolynomial.induction_on with
  | C f =>
    rw [mvSwap_C]
    induction f using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.map_C, mvSwap_C, MvPolynomial.map_C]
    | add f₁ f₂ hf₁ hf₂ => rw [map_add, map_add, hf₁, hf₂, ← map_add]
    | mul_X f₁ p hf₁ => rw [map_mul, map_mul, hf₁, MvPolynomial.map_X, mvSwap_X, ← map_mul]
  | add q₁ q₂ hq₁ hq₂ => rw [map_add, map_add, hq₁, hq₂]
  | mul_X q₁ m hq₁ => rw [map_mul, map_mul, hq₁, mvSwap_X, mvSwap_C, MvPolynomial.map_X]

lemma mvSwap_monomial_one {K σ τ : Type*} [CommRing K] (α : τ →₀ ℕ) :
    mvSwap (monomial α (1 : MvPolynomial σ K) : MvPolynomial τ (MvPolynomial σ K)) =
      C (monomial α (1 : K)) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
    MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd]
  refine Finsupp.prod_congr fun p _ => ?_
  rw [map_pow, map_pow, mvSwap_X]

lemma mvSwap_monomial {K σ τ : Type*} [CommRing K] (α : τ →₀ ℕ) (p : MvPolynomial σ K) :
    mvSwap (monomial α p : MvPolynomial τ (MvPolynomial σ K)) =
      C (monomial α (1 : K)) * MvPolynomial.map (C : K →+* MvPolynomial τ K) p := by
  have hm : (monomial α p : MvPolynomial τ (MvPolynomial σ K)) =
      C p * monomial α (1 : MvPolynomial σ K) := by
    rw [C_mul_monomial, mul_one]
  rw [hm, map_mul, mul_comm, mvSwap_C, mvSwap_monomial_one]

lemma mvSwap_inv_as_sum {K σ τ : Type*} [CommRing K]
    (q₀ : MvPolynomial σ (MvPolynomial τ K)) :
    q₀ = ∑ α ∈ (mvSwap q₀).support,
      C (monomial α (1 : K)) *
        MvPolynomial.map (C : K →+* MvPolynomial τ K) ((mvSwap q₀).coeff α) := by
  have h1 : q₀ = mvSwap (∑ α ∈ (mvSwap q₀).support, monomial α ((mvSwap q₀).coeff α)) := by
    rw [← (mvSwap q₀).as_sum, mvSwap_left_inv]
  conv_lhs => rw [h1, map_sum]
  refine Finset.sum_congr rfl fun α _ => mvSwap_monomial α ((mvSwap q₀).coeff α)

lemma baseChangeLiftK'_inj {K : Type} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime] :
    Function.Injective
      ((algebraMap (MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) K ⧸ I))
          (FractionRing (MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) K ⧸ I)))).comp
        (MvPolynomial.map (algebraMap K (MvPolynomial (Fin n) K ⧸ I)))) :=
  (IsFractionRing.injective _ _).comp
    (MvPolynomial.map_injective _ (algebraMap K (MvPolynomial (Fin n) K ⧸ I)).injective)

noncomputable def baseChangeLiftK' {K : Type} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime] :
    K' K n →+* FractionRing (MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) K ⧸ I)) :=
  IsFractionRing.lift (baseChangeLiftK'_inj I)

lemma baseChangeLiftK'_algebraMap {K : Type} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime] (f : PV K n) :
    baseChangeLiftK' I (algebraMap (PV K n) (K' K n) f) =
      algebraMap (MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) K ⧸ I))
        (FractionRing (MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) K ⧸ I)))
        (MvPolynomial.map (algebraMap K (MvPolynomial (Fin n) K ⧸ I)) f) :=
  IsFractionRing.lift_algebraMap (baseChangeLiftK'_inj I) f

noncomputable def baseChangeEval {K : Type} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime] :
    MvPolynomial (Fin n) (K' K n) →+*
      FractionRing (MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) K ⧸ I)) :=
  let A := MvPolynomial (Fin n) K ⧸ I
  let PVA := MvPolynomial (Fin n × Fin n) A
  let K₁V := FractionRing PVA
  MvPolynomial.eval₂Hom (baseChangeLiftK' I)
    (fun m => algebraMap PVA K₁V (C (Ideal.Quotient.mk I (X m))))

lemma baseChangeEval_C {K : Type} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime] (c : K' K n) :
    baseChangeEval I (C c) = baseChangeLiftK' I c :=
  MvPolynomial.eval₂Hom_C _ _ c

lemma baseChangeEval_X {K : Type} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime] (m : Fin n) :
    baseChangeEval I (X m) =
      algebraMap (MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) K ⧸ I))
        (FractionRing (MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) K ⧸ I)))
        (C (Ideal.Quotient.mk I (X m))) :=
  MvPolynomial.eval₂Hom_X' _ _ m

lemma baseChangeEval_map_algebraMap {K : Type} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime] (r : MvPolynomial (Fin n) K) :
    baseChangeEval I (MvPolynomial.map (algebraMap K (K' K n)) r) =
      algebraMap (MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) K ⧸ I))
        (FractionRing (MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) K ⧸ I)))
        (C (Ideal.Quotient.mk I r)) := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C, baseChangeEval_C]
    have hc : algebraMap K (K' K n) c = algebraMap (PV K n) (K' K n) (C c) := rfl
    rw [hc, baseChangeLiftK'_algebraMap, MvPolynomial.map_C]; rfl
  | add r₁ r₂ hr₁ hr₂ =>
    rw [map_add, map_add, hr₁, hr₂, ← map_add, ← map_add, ← map_add]
  | mul_X r₁ m hr₁ =>
    rw [map_mul, MvPolynomial.map_X, map_mul, hr₁, baseChangeEval_X, map_mul, map_mul, map_mul]

lemma baseChangeEval_C_genMat {K : Type} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime] (m j : Fin n) :
    baseChangeEval I (C (genMat K n m j)) =
      algebraMap (MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) K ⧸ I))
        (FractionRing (MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) K ⧸ I)))
        (X (m, j)) := by
  rw [baseChangeEval_C]
  change baseChangeLiftK' I (algebraMap (PV K n) (K' K n) (X (m, j))) = _
  rw [baseChangeLiftK'_algebraMap, MvPolynomial.map_X]

lemma ker_baseChangeEval {K : Type} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime] :
    Ideal.map (MvPolynomial.mapAlgHom (Algebra.ofId K (K' K n))).toRingHom I =
      RingHom.ker (baseChangeEval I) := by
  let R := MvPolynomial (Fin n) K
  let A := R ⧸ I
  let ιV := Fin n × Fin n
  let PVR := MvPolynomial (Fin n) (PV K n)
  let PVA := MvPolynomial ιV A
  let K₁V := FractionRing PVA
  let ψ₀ : PVR →+* PVA := (MvPolynomial.map (Ideal.Quotient.mk I)).comp mvSwap
  let mapR : R →+* MvPolynomial (Fin n) (K' K n) :=
    (MvPolynomial.mapAlgHom (Algebra.ofId K (K' K n))).toRingHom
  change Ideal.map mapR I = RingHom.ker (baseChangeEval I)
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change baseChangeEval I (MvPolynomial.map (algebraMap K (K' K n)) p) = 0
    rw [baseChangeEval_map_algebraMap I p, (Ideal.Quotient.eq_zero_iff_mem).mpr hp,
      map_zero, map_zero]
  · intro q hq
    rw [RingHom.mem_ker] at hq
    have hclear : ∀ u : MvPolynomial (Fin n) (K' K n), ∃ (s : PV K n) (q₀ : PVR), s ≠ 0 ∧
        MvPolynomial.map (algebraMap (PV K n) (K' K n)) q₀ =
          C (algebraMap (PV K n) (K' K n) s) * u := by
      intro u
      induction u using MvPolynomial.induction_on' with
      | monomial t c =>
        obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective (PV K n)⁰ c
        dsimp only at hab
        refine ⟨b, monomial t a, mem_nonZeroDivisors_iff_ne_zero.mp b.2, ?_⟩
        rw [MvPolynomial.map_monomial, ← hab, C_mul_monomial,
          IsLocalization.mk'_spec' (K' K n) a b]
      | add q₁ q₂ hq₁ hq₂ =>
        obtain ⟨s₁, p₁, hs₁, hp₁⟩ := hq₁
        obtain ⟨s₂, p₂, hs₂, hp₂⟩ := hq₂
        refine ⟨s₁ * s₂, C s₂ * p₁ + C s₁ * p₂, mul_ne_zero hs₁ hs₂, ?_⟩
        simp only [map_add, map_mul, map_C, hp₁, hp₂]
        ring
    obtain ⟨s, q₀, hs0, hq₀⟩ := hclear q
    have hψ_q₀ : ∀ r₀ : PVR,
        baseChangeEval I (MvPolynomial.map (algebraMap (PV K n) (K' K n)) r₀) =
          algebraMap PVA K₁V (ψ₀ r₀) := by
      intro r₀
      induction r₀ using MvPolynomial.induction_on with
      | C f =>
        rw [MvPolynomial.map_C, baseChangeEval_C, baseChangeLiftK'_algebraMap]
        show algebraMap PVA K₁V (MvPolynomial.map (algebraMap K A) f) =
          algebraMap PVA K₁V (MvPolynomial.map (Ideal.Quotient.mk I) (mvSwap (C f)))
        rw [mvSwap_C, MvPolynomial.map_map]; rfl
      | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, map_add, hp₁, hp₂, ← map_add, ← map_add]
      | mul_X p₁ m hp₁ =>
        rw [map_mul, MvPolynomial.map_X, map_mul, hp₁, baseChangeEval_X, map_mul, map_mul]
        have hX2 : ψ₀ (X m) = C (Ideal.Quotient.mk I (X m)) := by
          change MvPolynomial.map (Ideal.Quotient.mk I) (mvSwap (X m)) = _
          rw [mvSwap_X, MvPolynomial.map_C]
        rw [hX2]
    have hψ0 : ψ₀ q₀ = 0 := by
      apply IsFractionRing.injective PVA K₁V
      rw [map_zero, ← hψ_q₀ q₀, hq₀, map_mul, hq, mul_zero]
    have hcoeff_I : ∀ α : ιV →₀ ℕ, (mvSwap q₀).coeff α ∈ I := by
      intro α
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have h0 : (MvPolynomial.map (Ideal.Quotient.mk I) (mvSwap q₀)).coeff α = 0 := by
        change (ψ₀ q₀).coeff α = 0
        rw [hψ0, MvPolynomial.coeff_zero]
      rwa [MvPolynomial.coeff_map] at h0
    have hq₀_mem : MvPolynomial.map (algebraMap (PV K n) (K' K n)) q₀ ∈ Ideal.map mapR I := by
      rw [mvSwap_inv_as_sum q₀, map_sum]
      refine Ideal.sum_mem (Ideal.map mapR I) fun α _ => ?_
      rw [map_mul, MvPolynomial.map_map]
      have hcomp : (algebraMap (PV K n) (K' K n)).comp (C : K →+* PV K n) =
          algebraMap K (K' K n) := RingHom.ext fun _ => rfl
      rw [hcomp]
      exact Ideal.mul_mem_left (Ideal.map mapR I) _ (Ideal.mem_map_of_mem mapR (hcoeff_I α))
    rw [hq₀] at hq₀_mem
    have hsK : algebraMap (PV K n) (K' K n) s ≠ 0 :=
      (map_ne_zero_iff (algebraMap (PV K n) (K' K n))
        (IsFractionRing.injective (PV K n) (K' K n))).mpr hs0
    have hmul := Ideal.mul_mem_left (Ideal.map mapR I)
      (C (algebraMap (PV K n) (K' K n) s)⁻¹) hq₀_mem
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hsK, map_one, one_mul] at hmul

lemma ideal_map_baseChange_isPrime {K : Type} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime] :
    (Ideal.map (MvPolynomial.mapAlgHom (Algebra.ofId K (K' K n))).toRingHom I).IsPrime := by
  rw [ker_baseChangeEval I]
  exact RingHom.ker_isPrime (baseChangeEval I)

noncomputable def extLam {K : Type} [Field K] {n : ℕ}
    (lam : MvPolynomial (Fin n) K →ₗ[K] K) :
    MvPolynomial (Fin n) (K' K n) →ₗ[K' K n] K' K n where
  toFun p := ∑ s ∈ p.support, p.coeff s * algebraMap K (K' K n) (lam (monomial s 1))
  map_add' p q := by
    have hsub : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
    have h1 : ∀ (u : MvPolynomial (Fin n) (K' K n)) (S : Finset (Fin n →₀ ℕ)), u.support ⊆ S →
        (∑ s ∈ u.support, u.coeff s * algebraMap K (K' K n) (lam (monomial s 1))) =
        ∑ s ∈ S, u.coeff s * algebraMap K (K' K n) (lam (monomial s 1)) := by
      intro u S hS
      refine Finset.sum_subset hS fun s _ hs => ?_
      rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul]
    rw [h1 (p + q) _ hsub, h1 p (p.support ∪ q.support) Finset.subset_union_left,
      h1 q (p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => by rw [MvPolynomial.coeff_add, add_mul]
  map_smul' c p := by
    have hsub : (c • p).support ⊆ p.support := by
      intro s hs
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at hs
      exact MvPolynomial.mem_support_iff.mpr fun h0 => hs (by simp [h0])
    have h1 : (∑ s ∈ (c • p).support,
          (c • p).coeff s * algebraMap K (K' K n) (lam (monomial s 1))) =
        ∑ s ∈ p.support, (c • p).coeff s * algebraMap K (K' K n) (lam (monomial s 1)) := by
      refine Finset.sum_subset hsub fun s _ hs => ?_
      rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul]
    rw [h1, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by
      rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

lemma extLam_monomial {K : Type} [Field K] {n : ℕ}
    (lam : MvPolynomial (Fin n) K →ₗ[K] K) (s : Fin n →₀ ℕ) (c : K' K n) :
    extLam lam (monomial s c) = c * algebraMap K (K' K n) (lam (monomial s 1)) := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [extLam]
  · change ∑ t ∈ (monomial s c).support,
        (monomial s c).coeff t * algebraMap K (K' K n) (lam (monomial t 1)) = _
    rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton, MvPolynomial.coeff_monomial,
      if_pos rfl]

lemma ext_functional_vanishes_on_map {K : Type} [Field K] {n : ℕ}
    (L : Ideal (MvPolynomial (Fin n) K)) (lam : MvPolynomial (Fin n) K →ₗ[K] K)
    (hlamL : ∀ x ∈ L, lam x = 0) :
    (∀ r : MvPolynomial (Fin n) K,
      extLam lam (MvPolynomial.map (algebraMap K (K' K n)) r) = algebraMap K (K' K n) (lam r)) ∧
    (∀ q ∈ Ideal.map (MvPolynomial.mapAlgHom (Algebra.ofId K (K' K n))).toRingHom L,
      extLam lam q = 0) := by
  let R := MvPolynomial (Fin n) K
  let R' := MvPolynomial (Fin n) (K' K n)
  have hmap : ∀ r : R, extLam lam (MvPolynomial.map (algebraMap K (K' K n)) r) =
      algebraMap K (K' K n) (lam r) := by
    intro r
    induction r using MvPolynomial.induction_on' with
    | monomial s c =>
      rw [MvPolynomial.map_monomial, extLam_monomial]
      have hrm : (monomial s c : R) = c • monomial s (1 : K) := by
        ext t; simp [MvPolynomial.coeff_monomial]
      rw [hrm, map_smul, smul_eq_mul, map_mul]
    | add r₁ r₂ hr₁ hr₂ => simp [map_add, hr₁, hr₂]
  have hmul : ∀ (u : R') (l : R), l ∈ L →
      extLam lam (u * MvPolynomial.map (algebraMap K (K' K n)) l) = 0 := by
    intro u l hl
    induction u using MvPolynomial.induction_on' with
    | monomial t c =>
      have hmc : (monomial t c : R') = c • monomial t (1 : K' K n) := by
        ext s; simp [MvPolynomial.coeff_monomial]
      have heq : (monomial t c : R') * MvPolynomial.map (algebraMap K (K' K n)) l =
          c • MvPolynomial.map (algebraMap K (K' K n)) (monomial t (1 : K) * l) := by
        rw [hmc, smul_mul_assoc, map_mul, MvPolynomial.map_monomial,
          (algebraMap K (K' K n)).map_one]
      rw [heq, map_smul, hmap, hlamL _ (Ideal.mul_mem_left L _ hl), map_zero, smul_zero]
    | add u₁ u₂ hu₁ hu₂ =>
      rw [add_mul, map_add, hu₁, hu₂, add_zero]
  refine ⟨hmap, fun q hq => ?_⟩
  have hstrong : ∀ x ∈ Ideal.map (MvPolynomial.mapAlgHom (Algebra.ofId K (K' K n))).toRingHom L,
      ∀ u : R', extLam lam (u * x) = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨l, hl, rfl⟩ u
      exact hmul u l hl
    · intro u; simp
    · intro x y _ _ hx' hy' u; rw [mul_add, map_add, hx' u, hy' u, add_zero]
    · intro a x _ hx' u
      change extLam lam (u * (a * x)) = 0
      rw [← mul_assoc]
      exact hx' (u * a)
  simpa using hstrong q hq 1

lemma mem_ideal_map_baseChange_iff {K : Type} [Field K] {n : ℕ}
    (L : Ideal (MvPolynomial (Fin n) K)) (p : MvPolynomial (Fin n) K) :
    MvPolynomial.map (algebraMap K (K' K n)) p ∈
      Ideal.map (MvPolynomial.mapAlgHom (Algebra.ofId K (K' K n))).toRingHom L ↔ p ∈ L := by
  constructor
  · intro hp
    by_contra hnot
    let R := MvPolynomial (Fin n) K
    let Q := R ⧸ L
    have hmk : Ideal.Quotient.mk L p ≠ 0 :=
      fun h0 => hnot ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    let b := Module.Basis.ofVectorSpace K Q
    have hrepr_ne : b.repr (Ideal.Quotient.mk L p) ≠ 0 := by
      intro h0; exact hmk (b.repr.injective (by simpa using h0))
    obtain ⟨idx, hidx⟩ : ∃ i, b.repr (Ideal.Quotient.mk L p) i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hrepr_ne (Finsupp.ext hall)
    let f : Q →ₗ[K] K := (Finsupp.lapply idx).comp b.repr.toLinearMap
    have hf : f (Ideal.Quotient.mk L p) ≠ 0 := hidx
    let lam : R →ₗ[K] K := f.comp ((Submodule.mkQ L).restrictScalars K)
    have hlamL : ∀ x ∈ L, lam x = 0 := fun x hx => by
      simp [lam, Submodule.mkQ_apply, (Ideal.Quotient.eq_zero_iff_mem).mpr hx]
    obtain ⟨hmap, hideal⟩ := ext_functional_vanishes_on_map L lam hlamL
    have h0 := hideal _ hp
    rw [hmap] at h0
    have hlam0 : lam p = 0 := (algebraMap K (K' K n)).injective (by rw [map_zero]; exact h0)
    exact hf hlam0
  · exact fun hp => Ideal.mem_map_of_mem _ hp

/-! ### Chain rule and extraction of all `c × c` minors -/

lemma pderiv_linEquiv {K : Type} [Field K] {n : ℕ} (j : Fin n)
    (g : MvPolynomial (Fin n) (K' K n)) :
    MvPolynomial.pderiv j (linEquiv K n g) =
      ∑ m : Fin n, C (genMat K n m j) * linEquiv K n (MvPolynomial.pderiv m g) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    have hlinC : linEquiv K n (C a) = C a := by
      change linEquiv K n (algebraMap (K' K n) _ a) = algebraMap (K' K n) _ a
      exact AlgEquiv.commutes _ a
    simp [hlinC]
  | add g₁ g₂ hg₁ hg₂ =>
    simp only [map_add, hg₁, hg₂, mul_add, Finset.sum_add_distrib]
  | mul_X g₁ k hg₁ =>
    have hlinX : linEquiv K n (X k) = ∑ i : Fin n, C (genMat K n k i) * X i := by
      simp [linEquiv]
    rw [map_mul, pderiv_mul, hg₁]
    simp_rw [pderiv_mul]
    have hpk : MvPolynomial.pderiv j (linEquiv K n (X k)) = C (genMat K n k j) := by
      rw [hlinX, map_sum]
      simp only [pderiv_C_mul, pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hpk]
    have hrhs : (∑ m : Fin n, C (genMat K n m j) *
        linEquiv K n (MvPolynomial.pderiv m g₁ * X k + g₁ * MvPolynomial.pderiv m (X k))) =
        (∑ m : Fin n, C (genMat K n m j) * linEquiv K n (MvPolynomial.pderiv m g₁)) *
          linEquiv K n (X k) + linEquiv K n g₁ * C (genMat K n k j) := by
      simp_rw [map_add, map_mul, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => by ring
      · have h2 : ∀ m : Fin n, MvPolynomial.pderiv m (X k : MvPolynomial (Fin n) (K' K n)) =
            if k = m then 1 else 0 := fun m => by rw [pderiv_X, Pi.single_apply]
        simp_rw [h2]
        rw [Finset.sum_eq_single k]
        · simp [mul_comm]
        · intro m _ hmk; simp [Ne.symm hmk]
        · intro h; exact absurd (Finset.mem_univ k) h
    exact hrhs.symm

lemma det_column_linear_expand {K : Type} [Field K] {n c : ℕ} (hc : c ≤ n)
    (f : Fin c → MvPolynomial (Fin n) K) :
    let R := MvPolynomial (Fin n) K
    let R' := MvPolynomial (Fin n) (K' K n)
    let mapR : R →ₐ[K] R' := MvPolynomial.mapAlgHom (Algebra.ofId K (K' K n))
    Matrix.det (Matrix.of fun i j : Fin c =>
      ∑ m : Fin n, C (genMat K n m (Fin.castLE hc j)) * mapR (MvPolynomial.pderiv m (f i))) =
    ∑ τ : Fin c → Fin n,
      C (∏ j : Fin c, genMat K n (τ j) (Fin.castLE hc j)) * mapR (jacobianMinor f τ) := by
  intro R R' mapR
  rw [Matrix.det_apply]
  simp_rw [Matrix.of_apply, Fintype.prod_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [Finset.prod_mul_distrib]
  have hCprod : (∏ j : Fin c, (C (genMat K n (τ j) (Fin.castLE hc j)) : R')) =
      (C (∏ j : Fin c, genMat K n (τ j) (Fin.castLE hc j)) : R') := by
    rw [map_prod]
  calc ∑ π : Equiv.Perm (Fin c), Equiv.Perm.sign π •
        ((∏ j : Fin c, (C (genMat K n (τ j) (Fin.castLE hc j)) : R')) *
          ∏ j : Fin c, mapR (MvPolynomial.pderiv (τ j) (f (π j))))
      = ∑ π : Equiv.Perm (Fin c), (C (∏ j : Fin c, genMat K n (τ j) (Fin.castLE hc j)) : R') *
          (Equiv.Perm.sign π • ∏ j : Fin c, mapR (MvPolynomial.pderiv (τ j) (f (π j)))) := by
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [hCprod, mul_comm (C _), ← smul_mul_assoc, mul_comm]
    _ = (C (∏ j : Fin c, genMat K n (τ j) (Fin.castLE hc j)) : R') *
          ∑ π : Equiv.Perm (Fin c), Equiv.Perm.sign π •
            ∏ j : Fin c, mapR (MvPolynomial.pderiv (τ j) (f (π j))) :=
        (Finset.mul_sum _ _ _).symm
    _ = (C (∏ j : Fin c, genMat K n (τ j) (Fin.castLE hc j)) : R') * mapR (jacobianMinor f τ) := by
        congr 1
        rw [jacobianMinor, AlgHom.map_det, Matrix.det_apply]
        rfl

lemma pv_monomial_sum_eq_zero_imp {K : Type} [Field K] {n c : ℕ} (hc : c ≤ n)
    (a : (Fin c → Fin n) → K)
    (hpoly0 : (∑ τ : Fin c → Fin n,
      C (a τ) * ∏ j : Fin c, (X (τ j, Fin.castLE hc j) : PV K n)) = 0) :
    ∀ σ : Fin c → Fin n, a σ = 0 := by
  intro σ
  let mon : (Fin c → Fin n) → (Fin n × Fin n →₀ ℕ) :=
    fun τ => ∑ j : Fin c, Finsupp.single (τ j, Fin.castLE hc j) 1
  have hmon_eq : ∀ τ : Fin c → Fin n,
      (C (a τ) * ∏ j : Fin c, (X (τ j, Fin.castLE hc j) : PV K n)) =
        monomial (mon τ) (a τ) := by
    intro τ
    have hprod : (∏ j : Fin c, (X (τ j, Fin.castLE hc j) : PV K n)) =
        monomial (mon τ) (1 : K) := by
      have : ∀ (s : Finset (Fin c)),
          (∏ j ∈ s, (X (τ j, Fin.castLE hc j) : PV K n)) =
            monomial (∑ j ∈ s, Finsupp.single (τ j, Fin.castLE hc j) 1) (1 : K) := by
        intro s
        induction s using Finset.induction_on with
        | empty => rw [Finset.prod_empty, Finset.sum_empty, MvPolynomial.monomial_zero', map_one]
        | insert j s hj ih =>
          rw [Finset.prod_insert hj, Finset.sum_insert hj, ih]
          change monomial (Finsupp.single (τ j, Fin.castLE hc j) 1) 1 * _ = _
          rw [monomial_mul, one_mul]
      exact this Finset.univ
    rw [hprod, C_mul_monomial, mul_one]
  have hmon_inj : Function.Injective mon := by
    intro τ₁ τ₂ heq
    funext j
    have hval := congrArg (fun f : Fin n × Fin n →₀ ℕ => f (τ₁ j, Fin.castLE hc j)) heq
    simp only [mon, Finsupp.finsetSum_apply, Finsupp.single_apply] at hval
    have hlhs :
        (∑ x : Fin c, if (τ₁ x, Fin.castLE hc x) = (τ₁ j, Fin.castLE hc j) then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hxj
        rw [if_neg]; intro h
        exact hxj (Fin.castLE_injective hc (Prod.mk.inj h).2)
      · intro h; exact absurd (Finset.mem_univ j) h
    have hrhs : (∑ x : Fin c, if (τ₂ x, Fin.castLE hc x) = (τ₁ j, Fin.castLE hc j) then 1 else 0) =
        if τ₂ j = τ₁ j then 1 else 0 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hxj
        rw [if_neg]; intro h
        exact hxj (Fin.castLE_injective hc (Prod.mk.inj h).2)
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hlhs, hrhs] at hval
    by_contra hne
    rw [if_neg (Ne.symm hne)] at hval
    exact one_ne_zero hval
  have hcoeff := congrArg (MvPolynomial.coeff (mon σ)) hpoly0
  simp_rw [hmon_eq, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single σ] at hcoeff
  · rwa [if_pos rfl] at hcoeff
  · intro τ _ hτσ
    rw [if_neg (fun h => hτσ (hmon_inj h))]
  · intro h; exact absurd (Finset.mem_univ σ) h

lemma extract_all_minors {K : Type} [Field K] {n d : ℕ} (_hd : d ≤ n)
    (I₁ I₂ : Ideal (MvPolynomial (Fin n) K))
    (f : Fin (n - d) → MvPolynomial (Fin n) K)
    (hDy :
      Matrix.det (Matrix.of fun i j : Fin (n - d) =>
        MvPolynomial.pderiv (Fin.castLE (Nat.sub_le n d) j)
          (linEquiv K n (MvPolynomial.map (algebraMap K (K' K n)) (f i)))) ∈
        Ideal.map (((linEquiv K n).toAlgHom.restrictScalars K).comp
          (MvPolynomial.mapAlgHom (Algebra.ofId K (K' K n)))).toRingHom (I₁ ⊔ I₂)) :
    ∀ σ : Fin (n - d) → Fin n, jacobianMinor f σ ∈ I₁ ⊔ I₂ := by
  let c := n - d
  have hc : c ≤ n := Nat.sub_le n d
  let R := MvPolynomial (Fin n) K
  let R' := MvPolynomial (Fin n) (K' K n)
  let mapR : R →ₐ[K] R' := MvPolynomial.mapAlgHom (Algebra.ofId K (K' K n))
  let Φ : R →ₐ[K] R' := ((linEquiv K n).toAlgHom.restrictScalars K).comp mapR
  have hmem_map :
      Matrix.det (Matrix.of fun i j : Fin c =>
        ∑ m : Fin n, C (genMat K n m (Fin.castLE hc j)) * mapR (MvPolynomial.pderiv m (f i))) ∈
        Ideal.map mapR.toRingHom (I₁ ⊔ I₂) := by
    have hsymm : (linEquiv K n).symm
        (Matrix.det (Matrix.of fun i j : Fin c =>
          MvPolynomial.pderiv (Fin.castLE hc j) (linEquiv K n (mapR (f i))))) ∈
          Ideal.map mapR.toRingHom (I₁ ⊔ I₂) := by
      have hmap_eq : Ideal.map (linEquiv K n).symm.toRingHom (Ideal.map Φ.toRingHom (I₁ ⊔ I₂)) =
          Ideal.map mapR.toRingHom (I₁ ⊔ I₂) := by
        rw [Ideal.map_map]
        congr 1
        refine RingHom.ext fun p => ?_
        change (linEquiv K n).symm (linEquiv K n (mapR p)) = mapR p
        exact (linEquiv K n).symm_apply_apply _
      rw [← hmap_eq]
      exact Ideal.mem_map_of_mem _ hDy
    have hdet_eq : (linEquiv K n).symm.toRingHom
        (Matrix.det (Matrix.of fun i j : Fin c =>
          MvPolynomial.pderiv (Fin.castLE hc j) (linEquiv K n (mapR (f i))))) =
        Matrix.det (Matrix.of fun i j : Fin c =>
          ∑ m : Fin n,
            C (genMat K n m (Fin.castLE hc j)) * mapR (MvPolynomial.pderiv m (f i))) := by
      rw [RingHom.map_det]
      congr 1
      refine Matrix.ext fun i j => ?_
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        pderiv_linEquiv, map_sum, map_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hC : (linEquiv K n).symm.toRingHom (C (genMat K n m (Fin.castLE hc j))) =
          C (genMat K n m (Fin.castLE hc j)) :=
        AlgEquiv.commutes (linEquiv K n).symm _
      have hL : (linEquiv K n).symm.toRingHom (linEquiv K n (MvPolynomial.pderiv m (mapR (f i)))) =
          MvPolynomial.pderiv m (mapR (f i)) :=
        (linEquiv K n).symm_apply_apply _
      rw [hC, hL]
      congr 1
      exact MvPolynomial.pderiv_map
    rwa [← hdet_eq]
  rw [det_column_linear_expand hc f] at hmem_map
  intro σ
  by_contra hnot
  let L := I₁ ⊔ I₂
  have hmk : Ideal.Quotient.mk L (jacobianMinor f σ) ≠ 0 :=
    fun h0 => hnot ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  let b := Module.Basis.ofVectorSpace K (R ⧸ L)
  have hrepr_ne : b.repr (Ideal.Quotient.mk L (jacobianMinor f σ)) ≠ 0 := by
    intro h0; exact hmk (b.repr.injective (by simpa using h0))
  obtain ⟨idx, hidx⟩ : ∃ i, b.repr (Ideal.Quotient.mk L (jacobianMinor f σ)) i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hrepr_ne (Finsupp.ext hall)
  let φ : (R ⧸ L) →ₗ[K] K := (Finsupp.lapply idx).comp b.repr.toLinearMap
  have hφ : φ (Ideal.Quotient.mk L (jacobianMinor f σ)) ≠ 0 := hidx
  let lam : R →ₗ[K] K := φ.comp ((Submodule.mkQ L).restrictScalars K)
  have hlamL : ∀ x ∈ L, lam x = 0 := fun x hx => by
    simp [lam, Submodule.mkQ_apply, (Ideal.Quotient.eq_zero_iff_mem).mpr hx]
  obtain ⟨hmap_lam, hideal_lam⟩ := ext_functional_vanishes_on_map L lam hlamL
  have h0 : extLam lam (∑ τ : Fin c → Fin n,
      C (∏ j : Fin c, genMat K n (τ j) (Fin.castLE hc j)) * mapR (jacobianMinor f τ)) = 0 :=
    hideal_lam _ hmem_map
  rw [map_sum] at h0
  have hterm : ∀ τ : Fin c → Fin n,
      extLam lam (C (∏ j : Fin c, genMat K n (τ j) (Fin.castLE hc j)) * mapR (jacobianMinor f τ)) =
        algebraMap (PV K n) (K' K n)
          (C (lam (jacobianMinor f τ)) * ∏ j : Fin c, X (τ j, Fin.castLE hc j)) := by
    intro τ
    have hsmul : C (∏ j : Fin c, genMat K n (τ j) (Fin.castLE hc j)) * mapR (jacobianMinor f τ) =
        (∏ j : Fin c, genMat K n (τ j) (Fin.castLE hc j)) • mapR (jacobianMinor f τ) :=
      (MvPolynomial.smul_eq_C_mul _ _).symm
    rw [hsmul, map_smul]
    change (∏ j : Fin c, genMat K n (τ j) (Fin.castLE hc j)) •
      extLam lam (MvPolynomial.map (algebraMap K (K' K n)) (jacobianMinor f τ)) = _
    rw [hmap_lam, smul_eq_mul, map_mul, map_prod]
    simp only [genMat, Matrix.of_apply, mul_comm]
    rfl
  simp_rw [hterm, ← map_sum] at h0
  have hpoly0 : (∑ τ : Fin c → Fin n,
      C (lam (jacobianMinor f τ)) * ∏ j : Fin c, (X (τ j, Fin.castLE hc j) : PV K n)) = 0 :=
    (IsFractionRing.injective (PV K n) (K' K n)) (h0.trans (map_zero _).symm)
  exact hφ (pv_monomial_sum_eq_zero_imp hc (fun τ => lam (jacobianMinor f τ)) hpoly0 σ)


/-! ### Generic Linear Noether Normalization -/

lemma dehom_injective_on_homogeneous {F : Type*} [CommRing F] {c : ℕ} (r : Fin c) (M : ℕ) :
    let dehom : MvPolynomial (Fin c) F →ₐ[F] MvPolynomial {j : Fin c // j ≠ r} F :=
      MvPolynomial.aeval fun j : Fin c => if h : j = r then 1 else X ⟨j, h⟩
    ∀ w : MvPolynomial (Fin c) F, w.IsHomogeneous M → dehom w = 0 → w = 0 := by
  intro dehom w hw h0
  -- Each monomial s with s.degree = M maps to a distinct monomial s_r on {j // j ≠ r}
  let restr : (Fin c →₀ ℕ) → ({j : Fin c // j ≠ r} →₀ ℕ) :=
    fun s => s.comapDomain Subtype.val (Subtype.val_injective.injOn)
  have hdehom_mon : ∀ (s : Fin c →₀ ℕ) (a : F),
      dehom (monomial s a) = monomial (restr s) a := by
    intro s a
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hprod : (∏ j : Fin c, (if h : j = r then (1 : MvPolynomial {j : Fin c // j ≠ r} F)
          else X ⟨j, h⟩) ^ s j) =
        ∏ j : {j : Fin c // j ≠ r}, (X j : MvPolynomial {j : Fin c // j ≠ r} F) ^ (restr s j) := by
      have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin c))
        (fun j : Fin c => (if h : j = r then (1 : MvPolynomial {j : Fin c // j ≠ r} F)
          else X ⟨j, h⟩) ^ s j) (Finset.mem_univ r)
      rw [← hsplit, dif_pos rfl, one_pow, one_mul]
      refine Finset.prod_bij (fun (j : Fin c) (hj : j ∈ Finset.univ.erase r) =>
          (⟨j, (Finset.mem_erase.mp hj).1⟩ : {j : Fin c // j ≠ r}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun j hj => by
          have hne : j ≠ r := (Finset.mem_erase.mp hj).1
          rw [dif_neg hne]; rfl)
    rw [hprod]
    have hmon_prod : (∏ j : {j : Fin c // j ≠ r},
        (X j : MvPolynomial {j : Fin c // j ≠ r} F) ^ (restr s j)) =
        monomial (restr s) (1 : F) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [hmon_prod, Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, mul_one, C_mul_monomial, mul_one]
  have hrestr_inj : ∀ s₁ s₂ : Fin c →₀ ℕ,
      s₁.degree = M → s₂.degree = M → restr s₁ = restr s₂ → s₁ = s₂ := by
    intro s₁ s₂ h1 h2 hEq
    have hne : ∀ j : Fin c, j ≠ r → s₁ j = s₂ j := fun j hj =>
      congrArg (fun f : {j : Fin c // j ≠ r} →₀ ℕ => f ⟨j, hj⟩) hEq
    have hsum1 : s₁ r + ∑ j ∈ Finset.univ.erase r, s₁ j = M := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      have : s₁.degree = ∑ x : Fin c, s₁ x := by
        rw [Finsupp.degree_apply]
        exact Finset.sum_subset (Finset.subset_univ _)
          (fun x _ hx => Finsupp.notMem_support_iff.mp hx)
      rw [← this]; exact h1
    have hsum2 : s₂ r + ∑ j ∈ Finset.univ.erase r, s₂ j = M := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      have : s₂.degree = ∑ x : Fin c, s₂ x := by
        rw [Finsupp.degree_apply]
        exact Finset.sum_subset (Finset.subset_univ _)
          (fun x _ hx => Finsupp.notMem_support_iff.mp hx)
      rw [← this]; exact h2
    have hrest_eq : ∑ j ∈ Finset.univ.erase r, s₁ j = ∑ j ∈ Finset.univ.erase r, s₂ j :=
      Finset.sum_congr rfl fun j hj => hne j (Finset.mem_erase.mp hj).1
    have hr : s₁ r = s₂ r := by omega
    ext j
    by_cases hj : j = r
    · exact hj ▸ hr
    · exact hne j hj
  ext s
  rw [MvPolynomial.coeff_zero]
  by_cases hs : s ∈ w.support
  · have hdeg_s : s.degree = M := by
      rw [Finsupp.degree_eq_weight_one]; exact hw (MvPolynomial.mem_support_iff.mp hs)
    have hcoeff := congrArg (MvPolynomial.coeff (restr s)) h0
    rw [MvPolynomial.coeff_zero] at hcoeff
    have hwas : dehom w = ∑ t ∈ w.support, monomial (restr t) (w.coeff t) := by
      conv_lhs => rw [w.as_sum, map_sum]
      exact Finset.sum_congr rfl fun t _ => hdehom_mon t (w.coeff t)
    rw [hwas, MvPolynomial.coeff_sum] at hcoeff
    simp_rw [MvPolynomial.coeff_monomial] at hcoeff
    rw [Finset.sum_eq_single s] at hcoeff
    · rwa [if_pos rfl] at hcoeff
    · intro t ht hts
      rw [if_neg]
      intro hrt
      have hdeg_t : t.degree = M := by
        rw [Finsupp.degree_eq_weight_one]; exact hw (MvPolynomial.mem_support_iff.mp ht)
      exact hts (hrestr_inj t s hdeg_t hdeg_s hrt)
    · intro h; exact absurd hs h
  · exact MvPolynomial.notMem_support_iff.mp hs

lemma exists_homog_lift {F : Type*} [CommRing F] {c : ℕ} (r : Fin c) (M : ℕ)
    (u : MvPolynomial {j : Fin c // j ≠ r} F) (hu : u.totalDegree ≤ M) :
    let dehom : MvPolynomial (Fin c) F →ₐ[F] MvPolynomial {j : Fin c // j ≠ r} F :=
      MvPolynomial.aeval fun j : Fin c => if h : j = r then 1 else X ⟨j, h⟩
    ∃ v : MvPolynomial (Fin c) F, v.IsHomogeneous M ∧ dehom v = u := by
  intro dehom
  let liftMon : ({j : Fin c // j ≠ r} →₀ ℕ) → (Fin c →₀ ℕ) :=
    fun s => Finsupp.mapDomain Subtype.val s + Finsupp.single r (M - s.degree)
  let v : MvPolynomial (Fin c) F := ∑ s ∈ u.support, monomial (liftMon s) (u.coeff s)
  refine ⟨v, ?_, ?_⟩
  · refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin c) F M) fun s hs => ?_
    have hle : s.degree ≤ M := le_trans (MvPolynomial.le_totalDegree hs) hu
    apply MvPolynomial.isHomogeneous_monomial
    simp only [liftMon, map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega
  · conv_rhs => rw [u.as_sum]
    simp only [v, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin c))
      (fun j : Fin c => (if h : j = r then (1 : MvPolynomial {j : Fin c // j ≠ r} F)
        else X ⟨j, h⟩) ^ (liftMon s j)) (Finset.mem_univ r)
    rw [← hsplit, dif_pos rfl, one_pow, one_mul]
    have hprod : (∏ j ∈ Finset.univ.erase r,
        (if h : j = r then (1 : MvPolynomial {j : Fin c // j ≠ r} F) else X ⟨j, h⟩) ^
          (liftMon s j)) =
        ∏ j : {j : Fin c // j ≠ r}, (X j : MvPolynomial {j : Fin c // j ≠ r} F) ^ (s j) := by
      refine Finset.prod_bij (fun (j : Fin c) (hj : j ∈ Finset.univ.erase r) =>
          (⟨j, (Finset.mem_erase.mp hj).1⟩ : {j : Fin c // j ≠ r}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun j hj => by
          have hne : j ≠ r := (Finset.mem_erase.mp hj).1
          rw [dif_neg hne]
          congr 1
          simp only [liftMon, Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hne),
            add_zero]
          exact Finsupp.mapDomain_apply Subtype.val_injective s ⟨j, hne⟩)
    rw [hprod, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl

lemma trdeg_count_contra {K E : Type} [Field K] [Field E] [Algebra K E]
    {n d c : ℕ} (hcd : c + d = n) (hc1 : 1 ≤ c)
    (PVc : Type) [CommRing PVc] [IsDomain PVc] [Algebra K PVc]
    (hPVc_tr : Algebra.trdeg K PVc = ((n * c : ℕ) : Cardinal))
    (fPVc : PVc →ₐ[K] E) (hfPVc : Function.Injective fPVc)
    (ξ : Fin n → E) (hξ_tr : Algebra.trdeg K (Algebra.adjoin K (Set.range ξ)) ≤ (d : Cardinal))
    (genSet : Set E)
    (hgen_card : #genSet ≤ ((n * (c - 1) + (c - 1) : ℕ) : Cardinal))
    (hB_alg : Algebra.IsAlgebraic (Algebra.adjoin (Algebra.adjoin K (Set.range ξ)) genSet) E) :
    False := by
  let A_ξ : Subalgebra K E := Algebra.adjoin K (Set.range ξ)
  have htr_Kc : ((n * c : ℕ) : Cardinal) ≤ Algebra.trdeg K E := by
    rw [← hPVc_tr]
    exact trdeg_le_of_injective fPVc hfPVc
  have htr_E_eq : Algebra.trdeg K E = Algebra.trdeg K A_ξ + Algebra.trdeg A_ξ E :=
    (trdeg_add_eq K A_ξ (A := E)).symm
  have htr_B_le : Algebra.trdeg A_ξ E ≤ ((n * (c - 1) + (c - 1) : ℕ) : Cardinal) :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk A_ξ (A := E) genSet).trans hgen_card
  have hcontra : ((n * c : ℕ) : Cardinal) ≤ ((d + (n * (c - 1) + (c - 1)) : ℕ) : Cardinal) := by
    calc ((n * c : ℕ) : Cardinal) ≤ Algebra.trdeg K E := htr_Kc
      _ = Algebra.trdeg K A_ξ + Algebra.trdeg A_ξ E := htr_E_eq
      _ ≤ (d : Cardinal) + ((n * (c - 1) + (c - 1) : ℕ) : Cardinal) := add_le_add hξ_tr htr_B_le
      _ = ((d + (n * (c - 1) + (c - 1)) : ℕ) : Cardinal) := by push_cast; rfl
  have hnat : n * c ≤ d + (n * (c - 1) + (c - 1)) := by exact_mod_cast hcontra
  have hmul : n * c = n * (c - 1) + n := by
    have := Nat.mul_sub_left_distrib n c 1
    have : n * 1 ≤ n * c := Nat.mul_le_mul_left n hc1
    omega
  omega

lemma generic_linear_power_in_leadForm {K : Type} [Field K] {n d c : ℕ} (hcd : c + d = n)
    (I₁ : Ideal (MvPolynomial (Fin n) K)) [I₁.IsPrime]
    (htr_van : ∀ {E : Type} [Field E] [Algebra K E] (ξ : Fin n → E),
      (∀ p ∈ I₁, MvPolynomial.aeval ξ (MvPolynomial.homogeneousComponent p.totalDegree p) = 0) →
      Algebra.trdeg K (Algebra.adjoin K (Set.range ξ)) ≤ (d : Cardinal))
    (r : Fin c) :
    let PVc := MvPolynomial (Fin n × Fin c) K
    let Kc := FractionRing PVc
    let Tc := MvPolynomial (Fin c) Kc
    let Ψ : MvPolynomial (Fin n) K →ₐ[K] Tc :=
      MvPolynomial.aeval fun m : Fin n =>
        ∑ j : Fin c, C (algebraMap PVc Kc (MvPolynomial.X (m, j))) * X j
    ∃ (N : ℕ) (t : Finset (MvPolynomial (Fin n) K)) (a : MvPolynomial (Fin n) K → Tc),
      0 < N ∧ (∀ p ∈ t, p ∈ I₁) ∧
      (∀ p ∈ t, (a p).IsHomogeneous (N - p.totalDegree) ∧ p.totalDegree ≤ N) ∧
      (X r : Tc) ^ N = ∑ p ∈ t, a p * Ψ (MvPolynomial.homogeneousComponent p.totalDegree p) := by
  classical
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ r))
  let PVc := MvPolynomial (Fin n × Fin c) K
  let Kc := FractionRing PVc
  let Tc := MvPolynomial (Fin c) Kc
  let Ψ : MvPolynomial (Fin n) K →ₐ[K] Tc :=
    MvPolynomial.aeval fun m : Fin n =>
      ∑ j : Fin c, C (algebraMap PVc Kc (MvPolynomial.X (m, j))) * X j
  let Tr := MvPolynomial {j : Fin c // j ≠ r} Kc
  let dehom : Tc →ₐ[Kc] Tr :=
    MvPolynomial.aeval fun j : Fin c => if h : j = r then 1 else X ⟨j, h⟩
  let Ψr : MvPolynomial (Fin n) K →ₐ[K] Tr := (dehom.restrictScalars K).comp Ψ
  let S_gen : Set Tr :=
    { q | ∃ p ∈ I₁, q = Ψr (MvPolynomial.homogeneousComponent p.totalDegree p) }
  let Hr : Ideal Tr := Ideal.span S_gen
  have hHr_top : Hr = ⊤ := by
    by_contra hne_top
    obtain ⟨M, hM_max, hHr_le⟩ := Ideal.exists_le_maximal Hr hne_top
    have : M.IsMaximal := hM_max
    let : Field (Tr ⧸ M) := Ideal.Quotient.field M
    let E := Tr ⧸ M
    let mkM : Tr →+* E := Ideal.Quotient.mk M
    let ξ : Fin n → E := fun m => mkM (Ψr (X m))
    have hξ_van : ∀ p ∈ I₁,
        MvPolynomial.aeval ξ (MvPolynomial.homogeneousComponent p.totalDegree p) = 0 := by
      intro p hp
      have hcomp : MvPolynomial.aeval ξ = (Ideal.Quotient.mkₐ K M).comp Ψr := by
        apply MvPolynomial.algHom_ext; intro m; simp [ξ, mkM]
      rw [hcomp]
      change mkM (Ψr (MvPolynomial.homogeneousComponent p.totalDegree p)) = 0
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hHr_le (Ideal.subset_span ⟨p, hp, rfl⟩))
    have htr_ξ : Algebra.trdeg K (Algebra.adjoin K (Set.range ξ)) ≤ (d : Cardinal) :=
      htr_van (E := E) ξ hξ_van
    -- Let A_ξ = adjoin K (range ξ) ≤ E; adjoin the other variables v_{m,j} (j ≠ r) and β_j (j ≠ r)
    let A_ξ : Subalgebra K E := Algebra.adjoin K (Set.range ξ)
    let vE : Fin n → Fin c → E := fun m j => algebraMap Kc E (algebraMap PVc Kc (X (m, j)))
    let βE : {j : Fin c // j ≠ r} → E := fun j => mkM (X j)
    let genSet : Set E :=
      Set.range (fun p : Fin n × {j : Fin c // j ≠ r} => vE p.1 p.2.1) ∪ Set.range βE
    let B : Subalgebra A_ξ E := Algebra.adjoin A_ξ genSet
    -- Show B contains vE m r for every m, hence contains PVc, hence E is algebraic over B!
    have hvE_mem : ∀ (m : Fin n) (j : Fin c), vE m j ∈ (B : Set E) := by
      intro m j
      by_cases hj : j = r
      · rw [hj]
        have hξm : ξ m = vE m r + ∑ j' : {j : Fin c // j ≠ r}, vE m j'.1 * βE j' := by
          change mkM (dehom (Ψ (X m))) = _
          have hstep : mkM (dehom (Ψ (X m))) =
              ∑ j : Fin c, mkM (algebraMap Kc Tr (algebraMap PVc Kc (X (m, j)))) *
                mkM (if h : j = r then 1 else X ⟨j, h⟩) := by
            rw [show Ψ (X m) = ∑ j : Fin c, C (algebraMap PVc Kc (X (m, j))) * X j from
              MvPolynomial.aeval_X _ m, map_sum, map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
          rw [hstep]
          have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin c))
            (fun j : Fin c => mkM (algebraMap Kc Tr (algebraMap PVc Kc (X (m, j)))) *
              mkM (if h : j = r then 1 else X ⟨j, h⟩)) (Finset.mem_univ r)
          rw [← hsplit, dif_pos rfl, map_one, mul_one]
          congr 1
          refine Finset.sum_bij (fun (j : Fin c) (hj : j ∈ Finset.univ.erase r) =>
              (⟨j, (Finset.mem_erase.mp hj).1⟩ : {j : Fin c // j ≠ r}))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
            (fun j hj => by
              have hne : j ≠ r := (Finset.mem_erase.mp hj).1
              rw [dif_neg hne]; rfl)
        have hv_eq : vE m r = ξ m - ∑ j' : {j : Fin c // j ≠ r}, vE m j'.1 * βE j' :=
          eq_sub_of_add_eq hξm.symm
        rw [hv_eq]
        refine sub_mem ?_ (sum_mem fun j' _ => mul_mem ?_ ?_)
        · exact B.algebraMap_mem ⟨ξ m, Algebra.subset_adjoin ⟨m, rfl⟩⟩
        · exact Algebra.subset_adjoin (Or.inl ⟨(m, j'), rfl⟩)
        · exact Algebra.subset_adjoin (Or.inr ⟨j', rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl ⟨(m, ⟨j, hj⟩), rfl⟩)
    have hPVc_mem : ∀ f : PVc, algebraMap Kc E (algebraMap PVc Kc f) ∈ (B : Set E) := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C a =>
        have : algebraMap Kc E (algebraMap PVc Kc (C a)) = algebraMap K E a := rfl
        rw [this]
        exact B.algebraMap_mem ⟨algebraMap K E a, A_ξ.algebraMap_mem a⟩
      | add f₁ f₂ hf₁ hf₂ =>
        rw [map_add, map_add]; exact add_mem hf₁ hf₂
      | mul_X f₁ p hf₁ =>
        rw [map_mul, map_mul]; exact mul_mem hf₁ (hvE_mem p.1 p.2)
    have hB_alg : Algebra.IsAlgebraic B E := by
      have hKc_alg : ∀ z : Kc, IsAlgebraic B (algebraMap Kc E z) := by
        intro z
        obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective PVc⁰ z
        have hb0 : (b : PVc) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
        have hspec : algebraMap Kc E (algebraMap PVc Kc b) *
            algebraMap Kc E (IsLocalization.mk' Kc a b) =
            algebraMap Kc E (algebraMap PVc Kc a) := by
          rw [← map_mul, IsLocalization.mk'_spec' Kc a b]
        let bB : B := ⟨algebraMap Kc E (algebraMap PVc Kc b), hPVc_mem b⟩
        let aB : B := ⟨algebraMap Kc E (algebraMap PVc Kc a), hPVc_mem a⟩
        have hbB0 : bB ≠ 0 := by
          intro h0
          have h1 : algebraMap Kc E (algebraMap PVc Kc b) = 0 := congrArg Subtype.val h0
          have h2 : algebraMap PVc Kc b = 0 :=
            (algebraMap Kc E).injective (h1.trans (map_zero _).symm)
          exact hb0 (IsFractionRing.injective PVc Kc (h2.trans (map_zero _).symm))
        refine ⟨Polynomial.C bB * Polynomial.X - Polynomial.C aB, ?_, ?_⟩
        · intro h0
          have hc1 := congrArg (fun f : Polynomial B => f.coeff 1) h0
          simp at hc1
          exact hbB0 hc1
        · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
          exact sub_eq_zero.mpr hspec
      have hsub_alg : ∀ x : E, IsAlgebraic B x := by
        intro x
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
        induction u using MvPolynomial.induction_on with
        | C z => exact hKc_alg z
        | add u₁ u₂ hu₁ hu₂ => rw [map_add]; exact hu₁.add hu₂
        | mul_X u₁ j hu₁ =>
          rw [map_mul]
          exact hu₁.mul
            (isAlgebraic_algebraMap (⟨βE j, Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)⟩ : B))
      exact ⟨hsub_alg⟩
    have hPVc_tr : Algebra.trdeg K PVc = ((n * c : ℕ) : Cardinal) := by
      rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hfPVc : Function.Injective (IsScalarTower.toAlgHom K PVc E) := by
      intro x y hxy
      change algebraMap Kc E (algebraMap PVc Kc x) = algebraMap Kc E (algebraMap PVc Kc y) at hxy
      exact IsFractionRing.injective PVc Kc ((algebraMap Kc E).injective hxy)
    have hcard_gen : #genSet ≤ ((n * (c - 1) + (c - 1) : ℕ) : Cardinal) := by
      refine (Cardinal.mk_union_le _ _).trans ?_
      rw [Nat.cast_add, Nat.cast_mul]
      refine add_le_add (Cardinal.mk_range_le.trans ?_) (Cardinal.mk_range_le.trans ?_)
      · rw [Cardinal.mk_fintype, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype_compl,
          Fintype.card_fin, Fintype.card_unique, Nat.cast_mul]
      · rw [Cardinal.mk_fintype, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    exact trdeg_count_contra hcd hc1 PVc hPVc_tr (IsScalarTower.toAlgHom K PVc E) hfPVc
      ξ htr_ξ genSet hcard_gen hB_alg
  -- Now 1 ∈ Hr = Ideal.span S_gen, so express 1 as finite combination of Ψr(leadForm p)
  have h1 : (1 : Tr) ∈ Hr := by rw [hHr_top]; trivial
  rw [Submodule.mem_span_set] at h1
  obtain ⟨g, hg_supp, hg_sum⟩ := h1
  -- Extract for each q ∈ g.support a p ∈ I₁ with Ψr(leadForm p) = q
  have hex_p : ∀ q : Tr, q ∈ g.support → ∃ p ∈ I₁,
      Ψr (MvPolynomial.homogeneousComponent p.totalDegree p) = q := by
    intro q hq
    obtain ⟨p, hp, hpq⟩ := hg_supp hq
    exact ⟨p, hp, hpq.symm⟩
  -- Deduplicate by mapping g.support via choose into Finset (MvPolynomial (Fin n) K)
  let pick : Tr → MvPolynomial (Fin n) K := fun q =>
    if h : q ∈ g.support then (hex_p q h).choose else 0
  let t : Finset (MvPolynomial (Fin n) K) := g.support.image pick
  let coeff_p : MvPolynomial (Fin n) K → Tr := fun p =>
    ∑ q ∈ g.support.filter (fun q => pick q = p), g q
  have ht_mem : ∀ p ∈ t, p ∈ I₁ := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    simp only [pick, dif_pos hq]
    exact (hex_p q hq).choose_spec.1
  have h1_eq : (1 : Tr) =
      ∑ p ∈ t, coeff_p p * Ψr (MvPolynomial.homogeneousComponent p.totalDegree p) := by
    rw [← hg_sum, Finsupp.sum]
    have hfiber := Finset.sum_fiberwise_of_maps_to (s := g.support) (t := t) (g := pick)
      (fun q hq => Finset.mem_image.mpr ⟨q, hq, rfl⟩) (fun q => g q • q)
    rw [← hfiber]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [coeff_p, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq_mem : q ∈ g.support := (Finset.mem_filter.mp hq).1
    have hq_pick : pick q = p := (Finset.mem_filter.mp hq).2
    have hΨ_eq : Ψr (MvPolynomial.homogeneousComponent p.totalDegree p) = q := by
      rw [← hq_pick]
      simp only [pick, dif_pos hq_mem]
      exact (hex_p q hq_mem).choose_spec.2
    rw [hΨ_eq]
  -- Choose N ≥ (coeff_p p).totalDegree + p.totalDegree for all p ∈ t, and N > 0
  let N : ℕ := (∑ p ∈ t, ((coeff_p p).totalDegree + p.totalDegree)) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_ge : ∀ p ∈ t, (coeff_p p).totalDegree + p.totalDegree ≤ N := by
    intro p hp
    have := Finset.single_le_sum (f := fun x => (coeff_p x).totalDegree + x.totalDegree)
      (fun _ _ => Nat.zero_le _) hp
    omega
  have hhom_a : ∀ p ∈ t, ∃ ap : Tc,
      ap.IsHomogeneous (N - p.totalDegree) ∧ dehom ap = coeff_p p := by
    intro p hp
    have hle : (coeff_p p).totalDegree ≤ N - p.totalDegree := by
      have := hN_ge p hp; omega
    exact exists_homog_lift r (N - p.totalDegree) (coeff_p p) hle
  let a : MvPolynomial (Fin n) K → Tc := fun p =>
    if h : p ∈ t then (hhom_a p h).choose else 0
  have hΨ_hom : ∀ (m : ℕ) (q : MvPolynomial (Fin n) K),
      q.IsHomogeneous m → (Ψ q).IsHomogeneous m := by
    intro m q hq
    rw [q.as_sum, map_sum]
    refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin c) Kc m) fun s hs => ?_
    have hdeg : s.degree = m := by
      rw [Finsupp.degree_eq_weight_one]; exact hq (MvPolynomial.mem_support_iff.mp hs)
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hC : (algebraMap K Tc (q.coeff s)).IsHomogeneous 0 := by
      change (C (algebraMap K Kc (q.coeff s)) : Tc).IsHomogeneous 0
      exact MvPolynomial.isHomogeneous_C _ _
    have hlin : ∀ i : Fin n, (Ψ (X i)).IsHomogeneous 1 := by
      intro i
      simp only [Ψ, aeval_X]
      refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin c) Kc 1) fun j _ => ?_
      have := (MvPolynomial.isHomogeneous_C (Fin c) (algebraMap PVc Kc (X (i, j)))).mul
        (MvPolynomial.isHomogeneous_X Kc j)
      simpa using this
    have hprod : (∏ i : Fin n, (Ψ (X i)) ^ s i).IsHomogeneous (∑ i : Fin n, s i) := by
      have : ∀ (S : Finset (Fin n)),
          (∏ i ∈ S, (Ψ (X i)) ^ s i).IsHomogeneous (∑ i ∈ S, s i) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp [MvPolynomial.isHomogeneous_one]
        | insert i S hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi]
          have hpow : ((Ψ (X i)) ^ s i).IsHomogeneous (s i) := by
            simpa using (hlin i).pow (s i)
          exact hpow.mul ih
      exact this Finset.univ
    have hsum_eq : (∑ i : Fin n, s i) = m := by
      rw [Finsupp.degree_apply] at hdeg
      rw [← hdeg]
      exact (Finset.sum_subset (Finset.subset_univ _)
        (fun x _ hx => Finsupp.notMem_support_iff.mp hx)).symm
    rw [hsum_eq] at hprod
    have := hC.mul hprod
    simpa [Ψ] using this
  refine ⟨N, t, a, hN_pos, ht_mem, fun p hp => ?_, ?_⟩
  · refine ⟨?_, by have := hN_ge p hp; omega⟩
    simp only [a, dif_pos hp]
    exact (hhom_a p hp).choose_spec.1
  · let W : Tc := ∑ p ∈ t, a p * Ψ (MvPolynomial.homogeneousComponent p.totalDegree p)
    have hW_hom : W.IsHomogeneous N := by
      refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin c) Kc N) fun p hp => ?_
      have ha_hom : (a p).IsHomogeneous (N - p.totalDegree) := by
        simp only [a, dif_pos hp]; exact (hhom_a p hp).choose_spec.1
      have hΨp_hom :
          (Ψ (MvPolynomial.homogeneousComponent p.totalDegree p)).IsHomogeneous p.totalDegree :=
        hΨ_hom _ _ (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
      have hle : p.totalDegree ≤ N := by have := hN_ge p hp; omega
      have := ha_hom.mul hΨp_hom
      rwa [Nat.sub_add_cancel hle] at this
    have hXr_hom : ((X r : Tc) ^ N).IsHomogeneous N := by
      simpa using (MvPolynomial.isHomogeneous_X Kc r).pow N
    have hdiff_hom : ((X r : Tc) ^ N - W).IsHomogeneous N := hXr_hom.sub hW_hom
    have hdehom_eq : dehom ((X r : Tc) ^ N - W) = 0 := by
      rw [map_sub, map_pow]
      have hXr : dehom (X r) = 1 := by
        rw [show dehom (X r) = if h : r = r then 1 else X ⟨r, h⟩ from MvPolynomial.aeval_X _ r,
          dif_pos rfl]
      rw [hXr, one_pow, sub_eq_zero]
      simp only [W, map_sum, map_mul]
      rw [h1_eq]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hap : dehom (a p) = coeff_p p := by
        simp only [a, dif_pos hp]; exact (hhom_a p hp).choose_spec.2
      rw [hap]; rfl
    exact sub_eq_zero.mp (dehom_injective_on_homogeneous r N _ hdiff_hom hdehom_eq)


/-! ### Part 5A: Lifting power relations in `Tc` to `Module.Finite S' (By ⧸ J₁)` and injectivity -/

lemma totalDegree_le_of_isHomogeneous {R : Type*} [CommRing R] {σ : Type*} {m : ℕ}
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous m) : p.totalDegree ≤ m := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs => ?_
  have hdeg : s.degree = m := by
    rw [Finsupp.degree_eq_weight_one]; exact hp (MvPolynomial.mem_support_iff.mp hs)
  rw [← hdeg]; rfl

lemma totalDegree_sub_leadForm_lt {K : Type*} [CommRing K] {σ : Type*}
    {p : MvPolynomial σ K} (hpos : 0 < p.totalDegree) :
    (p - MvPolynomial.homogeneousComponent p.totalDegree p).totalDegree < p.totalDegree := by
  rw [MvPolynomial.totalDegree, Finset.sup_lt_iff hpos]
  intro s hs
  have hcoeff : (p - MvPolynomial.homogeneousComponent p.totalDegree p).coeff s ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_homogeneousComponent] at hcoeff
  by_cases hdeg : s.degree = p.totalDegree
  · rw [if_pos hdeg, sub_self] at hcoeff; exact absurd rfl hcoeff
  · rw [if_neg hdeg, sub_zero] at hcoeff
    have hmem : s ∈ p.support := MvPolynomial.mem_support_iff.mpr hcoeff
    exact lt_of_le_of_ne (MvPolynomial.le_totalDegree hmem) hdeg

lemma module_finite_of_power_mod_lt {S : Type*} [CommRing S] {c : ℕ}
    (J : Ideal (MvPolynomial (Fin c) S))
    (hpow : ∀ r : Fin c, ∃ (N : ℕ) (rem : MvPolynomial (Fin c) S),
      0 < N ∧ rem.totalDegree < N ∧ (X r : MvPolynomial (Fin c) S) ^ N - rem ∈ J) :
    Module.Finite S (MvPolynomial (Fin c) S ⧸ J) := by
  classical
  let By := MvPolynomial (Fin c) S
  let N_of : Fin c → ℕ := fun r => (hpow r).choose
  let rem_of : Fin c → By := fun r => (hpow r).choose_spec.choose
  have hN_pos : ∀ r, 0 < N_of r := fun r => (hpow r).choose_spec.choose_spec.1
  have hrem_deg : ∀ r, (rem_of r).totalDegree < N_of r :=
    fun r => (hpow r).choose_spec.choose_spec.2.1
  have hmem_J : ∀ r, (X r : By) ^ N_of r - rem_of r ∈ J :=
    fun r => (hpow r).choose_spec.choose_spec.2.2
  let M₀ : ℕ := ∑ r : Fin c, N_of r
  -- Finite set of exponent vectors with ∑ r, e r ≤ M₀
  let finExps : Finset (Fin c → ℕ) :=
    Fintype.piFinset (fun r : Fin c => Finset.range (N_of r))
  let genSet : Finset (By ⧸ J) :=
    finExps.image
      (fun e => Ideal.Quotient.mk J (monomial (Finsupp.equivFunOnFinite.symm e) (1 : S)))
  let W : Submodule S (By ⧸ J) := Submodule.span S (genSet : Set (By ⧸ J))
  have hmon_mem : ∀ (k : ℕ) (s : Fin c →₀ ℕ), s.degree = k →
      Ideal.Quotient.mk J (monomial s (1 : S)) ∈ W := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro s hs
      by_cases hall : ∀ r : Fin c, s r < N_of r
      · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ?_))
        refine ⟨fun r => s r, Fintype.mem_piFinset.mpr fun r => Finset.mem_range.mpr (hall r), ?_⟩
        have heq : Finsupp.equivFunOnFinite.symm (fun r => s r) = s := by ext r; rfl
        rw [heq]
      · push Not at hall
        obtain ⟨r, hr⟩ := hall
        let s' : Fin c →₀ ℕ := s - Finsupp.single r (N_of r)
        have hs_eq : s = Finsupp.single r (N_of r) + s' := by
          ext j
          simp only [s', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hj : r = j
          · subst hj; simp only [↓reduceIte]; omega
          · simp [hj]
        have hmon_split :
            (monomial s (1 : S) : By) = (X r : By) ^ N_of r * monomial s' (1 : S) := by
          rw [X_pow_eq_monomial, monomial_mul, one_mul, ← hs_eq]
        have hmk_eq : Ideal.Quotient.mk J (monomial s (1 : S)) =
            Ideal.Quotient.mk J (rem_of r * monomial s' (1 : S)) := by
          rw [hmon_split]
          symm; rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
          have : rem_of r * monomial s' (1 : S) - (X r : By) ^ N_of r * monomial s' (1 : S) =
              -((X r : By) ^ N_of r - rem_of r) * monomial s' (1 : S) := by ring
          rw [this]
          exact Ideal.mul_mem_right _ J (J.neg_mem (hmem_J r))
        rw [hmk_eq]
        have hsum_rem : rem_of r * monomial s' (1 : S) =
            ∑ t ∈ (rem_of r).support,
              (rem_of r).coeff t • monomial (t + s') (1 : S) := by
          conv_lhs => rw [(rem_of r).as_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [monomial_mul, mul_one]
          ext u; simp [MvPolynomial.coeff_monomial]
        rw [hsum_rem, map_sum]
        refine Submodule.sum_mem W fun t ht => ?_
        have hsmul : Ideal.Quotient.mk J ((rem_of r).coeff t • monomial (t + s') (1 : S)) =
            (rem_of r).coeff t • Ideal.Quotient.mk J (monomial (t + s') (1 : S)) :=
          map_smul (Ideal.Quotient.mkₐ S J) _ _
        rw [hsmul]
        refine Submodule.smul_mem W _ (ih (t + s').degree ?_ (t + s') rfl)
        have ht_lt : t.degree < N_of r :=
          lt_of_le_of_lt (MvPolynomial.le_totalDegree ht) (hrem_deg r)
        have hs_deg : s.degree = N_of r + s'.degree := by
          rw [hs_eq, map_add, Finsupp.degree_single]
        rw [map_add, ← hs, hs_deg]
        omega
  refine Module.Finite.of_fg_top ⟨genSet, ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem W fun s _ => ?_
  have hm : (monomial s (p.coeff s) : By) = p.coeff s • monomial s (1 : S) := by
    ext u; simp [MvPolynomial.coeff_monomial]
  rw [hm]
  have hsmul : Ideal.Quotient.mk J (p.coeff s • monomial s (1 : S)) =
      p.coeff s • Ideal.Quotient.mk J (monomial s (1 : S)) :=
    map_smul (Ideal.Quotient.mkₐ S J) _ _
  rw [hsmul]
  exact Submodule.smul_mem W _ (hmon_mem s.degree s rfl)

/-! ### Part 5B: Case 2 Separability (`c ≤ finrank K₁ W → Algebra.IsSeparable L' K₁'`) -/

lemma exists_nonzero_minor_of_finrank_ge {K : Type} [Field K] {n c : ℕ}
    (S : Set (Fin n → K))
    (hrank : c ≤ Module.finrank K (Submodule.span K S)) :
    ∃ (rows : Fin c → Fin n → K) (τ : Fin c → Fin n),
      (∀ i, rows i ∈ S) ∧
      (Matrix.of fun i j : Fin c => rows i (τ j)).det ≠ 0 := by
  classical
  obtain ⟨B, hB_sub, hB_span, hB_ind⟩ := exists_linearIndependent K S
  let bW : Module.Basis B K (Submodule.span K S) :=
    (Module.Basis.span hB_ind).map
      (LinearEquiv.ofEq _ _ (by rw [Subtype.range_coe]; exact hB_span))
  have hB_fin : Finite B := Module.Finite.finite_basis bW
  let : Fintype B := Fintype.ofFinite B
  have hB_card : c ≤ Fintype.card B := by
    rw [← Module.finrank_eq_card_basis bW]; exact hrank
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hB_card : Fintype.card (Fin c) ≤ Fintype.card B)
  let rows : Fin c → Fin n → K := fun i => (emb i).1
  have hrows_mem : ∀ i, rows i ∈ S := fun i => hB_sub (emb i).2
  have hrows_ind : LinearIndependent K rows := hB_ind.comp emb emb.injective
  -- Now the c × n matrix J has linearly independent rows, so its column span is ⊤ in (Fin c → K)!
  let J : Matrix (Fin c) (Fin n) K := Matrix.of fun i m => rows i m
  have hcol_span : Submodule.span K (Set.range fun m : Fin n => fun i : Fin c => J i m) = ⊤ := by
    have hrank_J : Module.finrank K (LinearMap.range J.mulVecLin) = c := by
      have hvec_inj : Function.Injective Jᵀ.mulVecLin := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro a ha
        rw [LinearMap.mem_ker] at ha
        have hsum : ∑ i : Fin c, a i • rows i = 0 := by
          funext m
          have hm := congrFun ha m
          simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm, J] using hm
        have := Fintype.linearIndependent_iff.mp hrows_ind a hsum
        funext i; exact this i
      have hrank_vec : Module.finrank K (LinearMap.range Jᵀ.mulVecLin) = c := by
        rw [LinearMap.finrank_range_of_inj hvec_inj, Module.finrank_fin_fun]
      have hT : Jᵀ.rank = J.rank := Matrix.rank_transpose J
      rw [Matrix.rank, Matrix.rank] at hT
      exact hT.symm.trans hrank_vec
    have hrange_top : LinearMap.range J.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hrank_J, Module.finrank_fin_fun])
    rw [eq_top_iff]
    intro v _
    have hv : v ∈ LinearMap.range J.mulVecLin := hrange_top.symm ▸ trivial
    obtain ⟨w, rfl⟩ := hv
    have hlin : J.mulVecLin w = ∑ m : Fin n, w m • (fun i : Fin c => J i m) := by
      funext i
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hlin]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  obtain ⟨C, hC_sub, hC_span, hC_ind⟩ :=
    exists_linearIndependent K (Set.range fun m : Fin n => fun i : Fin c => J i m)
  let bC : Module.Basis C K (Fin c → K) :=
    (Module.Basis.span hC_ind).map
      ((LinearEquiv.ofEq _ (⊤ : Submodule K (Fin c → K))
        (by rw [Subtype.range_coe]; exact hC_span.trans hcol_span)).trans Submodule.topEquiv)
  have hC_fin : Finite C := Module.Finite.finite_basis bC
  let : Fintype C := Fintype.ofFinite C
  have hC_card : Fintype.card C = c := by
    rw [← Module.finrank_eq_card_basis bC, Module.finrank_fin_fun]
  let eC : Fin c ≃ C := Fintype.equivOfCardEq (by simp [hC_card])
  let τ : Fin c → Fin n := fun j => (hC_sub (eC j).2).choose
  have hτ_spec : ∀ j : Fin c, (fun i : Fin c => J i (τ j)) = (eC j).1 :=
    fun j => (hC_sub (eC j).2).choose_spec
  refine ⟨rows, τ, hrows_mem, ?_⟩
  let M : Matrix (Fin c) (Fin c) K := Matrix.of fun i j => rows i (τ j)
  have hM_cols_ind : LinearIndependent K (fun j : Fin c => fun i : Fin c => M i j) := by
    have : (fun j : Fin c => fun i : Fin c => M i j) = fun j => (eC j).1 := by
      funext j; exact hτ_spec j
    rw [this]
    exact hC_ind.comp eC eC.injective
  intro hdet0
  have hM_ker : ∃ w : Fin c → K, w ≠ 0 ∧ M.mulVec w = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  obtain ⟨w, hw0, hMw⟩ := hM_ker
  have hsum : ∑ j : Fin c, w j • (fun i : Fin c => M i j) = 0 := by
    funext i
    have hi := congrFun hMw i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
  have hall0 := Fintype.linearIndependent_iff.mp hM_cols_ind w hsum
  exact hw0 (funext hall0)

lemma isSeparable_of_D_generators_eq_zero {K' : Type} [Field K'] {c d : ℕ}
    (J₁ : Ideal (MvPolynomial (Fin c) (MvPolynomial (Fin d) K'))) [J₁.IsPrime]
    [Algebra (FractionRing (MvPolynomial (Fin d) K'))
      (FractionRing (MvPolynomial (Fin c) (MvPolynomial (Fin d) K') ⧸ J₁))]
    [IsScalarTower (MvPolynomial (Fin d) K')
      (FractionRing (MvPolynomial (Fin d) K'))
      (FractionRing (MvPolynomial (Fin c) (MvPolynomial (Fin d) K') ⧸ J₁))]
    [IsScalarTower (MvPolynomial (Fin d) K')
      (MvPolynomial (Fin c) (MvPolynomial (Fin d) K') ⧸ J₁)
      (FractionRing (MvPolynomial (Fin c) (MvPolynomial (Fin d) K') ⧸ J₁))]
    (hfin : FiniteDimensional (FractionRing (MvPolynomial (Fin d) K'))
      (FractionRing (MvPolynomial (Fin c) (MvPolynomial (Fin d) K') ⧸ J₁)))
    (hDX : ∀ j : Fin c,
      KaehlerDifferential.D (FractionRing (MvPolynomial (Fin d) K'))
        (FractionRing (MvPolynomial (Fin c) (MvPolynomial (Fin d) K') ⧸ J₁))
        (@algebraMap (MvPolynomial (Fin c) (MvPolynomial (Fin d) K') ⧸ J₁)
          (FractionRing (MvPolynomial (Fin c) (MvPolynomial (Fin d) K') ⧸ J₁))
          (Ideal.Quotient.commRing J₁).toCommSemiring _ _
          (Ideal.Quotient.mk J₁ (X j))) = 0) :
    Algebra.IsSeparable (FractionRing (MvPolynomial (Fin d) K'))
      (FractionRing (MvPolynomial (Fin c) (MvPolynomial (Fin d) K') ⧸ J₁)) := by
  let S' := MvPolynomial (Fin d) K'
  let By := MvPolynomial (Fin c) S'
  let A₁ := By ⧸ J₁
  let L' := FractionRing S'
  let K₁ := FractionRing A₁
  let D := KaehlerDifferential.D L' K₁
  let ι₁ := @algebraMap A₁ K₁ (Ideal.Quotient.commRing J₁).toCommSemiring _ _
  have hD_A₁ : ∀ a : A₁, D (ι₁ a) = 0 := by
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction p using MvPolynomial.induction_on with
    | C s =>
      have hs : ι₁ (Ideal.Quotient.mk J₁ (C s)) = algebraMap L' K₁ (algebraMap S' L' s) := by
        rw [← IsScalarTower.algebraMap_apply S' L' K₁ s]
        exact IsScalarTower.algebraMap_apply S' A₁ K₁ s
      rw [hs, Derivation.map_algebraMap]
    | add p q hp hq =>
      rw [map_add, map_add, map_add, hp, hq, add_zero]
    | mul_X p j hp =>
      rw [map_mul, map_mul, Derivation.leibniz, hp, hDX j, smul_zero, smul_zero, add_zero]
  have hD_K₁ : ∀ z : K₁, D z = 0 := by
    intro z
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A₁) z
    change D (ι₁ a / ι₁ b) = 0
    rw [Derivation.leibniz_div, hD_A₁ a, hD_A₁ b, smul_zero, smul_zero, sub_self, smul_zero]
  have hsub : Subsingleton (KaehlerDifferential L' K₁) := by
    have htop : Submodule.span K₁ (Set.range D) = ⊤ :=
      KaehlerDifferential.span_range_derivation L' K₁
    have hbot : Submodule.span K₁ (Set.range D) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨z, rfl⟩
      exact hD_K₁ z
    have htb : (⊤ : Submodule K₁ (KaehlerDifferential L' K₁)) = ⊥ := htop.symm.trans hbot
    exact subsingleton_iff.mpr fun x y => by
      have hx : x = 0 := (Submodule.mem_bot K₁).mp (htb ▸ Submodule.mem_top)
      have hy : y = 0 := (Submodule.mem_bot K₁).mp (htb ▸ Submodule.mem_top)
      rw [hx, hy]
  have hunram : Algebra.FormallyUnramified L' K₁ := ⟨hsub⟩
  have : Module.Finite L' K₁ := hfin
  have : Algebra.FiniteType L' K₁ := Module.Finite.finiteType (R := L') K₁
  have : Algebra.EssFiniteType L' K₁ := Algebra.EssFiniteType.of_finiteType L' K₁
  exact Algebra.FormallyUnramified.isSeparable L' K₁


/-! ### 6A: `degLt` and lifting `leadForm` power relations to `By` -/

def degLt {S : Type*} [CommRing S] {σ : Type*} (w : MvPolynomial σ S) (m : ℕ) : Prop :=
  ∀ s ∈ w.support, s.degree < m

lemma degLt_zero {S : Type*} [CommRing S] {σ : Type*} (m : ℕ) :
    degLt (0 : MvPolynomial σ S) m := by
  intro s hs; simp at hs

lemma degLt_add {S : Type*} [CommRing S] {σ : Type*} {w₁ w₂ : MvPolynomial σ S} {m : ℕ}
    (h₁ : degLt w₁ m) (h₂ : degLt w₂ m) : degLt (w₁ + w₂) m := by
  classical
  intro s hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
  · exact h₁ s h
  · exact h₂ s h

lemma degLt_neg {S : Type*} [CommRing S] {σ : Type*} {w : MvPolynomial σ S} {m : ℕ}
    (h : degLt w m) : degLt (-w) m := by
  intro s hs
  exact h s (by rwa [MvPolynomial.support_neg] at hs)

lemma degLt_sub {S : Type*} [CommRing S] {σ : Type*} {w₁ w₂ : MvPolynomial σ S} {m : ℕ}
    (h₁ : degLt w₁ m) (h₂ : degLt w₂ m) : degLt (w₁ - w₂) m := by
  rw [sub_eq_add_neg]; exact degLt_add h₁ (degLt_neg h₂)

lemma degLt_sum {S α : Type*} [CommRing S] {σ : Type*} (t : Finset α)
    (f : α → MvPolynomial σ S) (m : ℕ) (h : ∀ i ∈ t, degLt (f i) m) :
    degLt (∑ i ∈ t, f i) m := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [degLt_zero]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact degLt_add (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma degLt_C {S : Type*} [CommRing S] {σ : Type*} (a : S) {m : ℕ} (hm : 0 < m) :
    degLt (C a : MvPolynomial σ S) m := by
  classical
  intro s hs
  have h0 : s = 0 := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, if_neg (Ne.symm hne)] at hs
    exact hs rfl
  subst h0; simpa using hm

lemma degLt_of_totalDegree_lt {S : Type*} [CommRing S] {σ : Type*} {w : MvPolynomial σ S} {m : ℕ}
    (h : w.totalDegree < m) : degLt w m :=
  fun _ hs => lt_of_le_of_lt (MvPolynomial.le_totalDegree hs) h

lemma totalDegree_lt_of_degLt {S : Type*} [CommRing S] {σ : Type*} {w : MvPolynomial σ S} {m : ℕ}
    (hm : 0 < m) (h : degLt w m) : w.totalDegree < m := by
  rw [MvPolynomial.totalDegree, Finset.sup_lt_iff hm]
  exact h

lemma degLt_mul_left {S : Type*} [CommRing S] {σ : Type*} {w₁ w₂ : MvPolynomial σ S}
    {m₁ m₂ : ℕ} (h₁ : degLt w₁ m₁) (h₂ : w₂.totalDegree ≤ m₂) :
    degLt (w₁ * w₂) (m₁ + m₂) := by
  classical
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hs
  obtain ⟨⟨s₁, s₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hs_eq : s₁ + s₂ = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
  have h1 : s₁ ∈ w₁.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have h2 : s₂ ∈ w₂.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  have hd1 : s₁.degree < m₁ := h₁ s₁ h1
  have hd2 : s₂.degree ≤ m₂ := le_trans (MvPolynomial.le_totalDegree h2) h₂
  rw [← hs_eq, map_add]
  omega

lemma degLt_mul_right {S : Type*} [CommRing S] {σ : Type*} {w₁ w₂ : MvPolynomial σ S}
    {m₁ m₂ : ℕ} (h₁ : w₁.totalDegree ≤ m₁) (h₂ : degLt w₂ m₂) :
    degLt (w₁ * w₂) (m₁ + m₂) := by
  rw [mul_comm, add_comm]
  exact degLt_mul_left h₂ h₁

lemma totalDegree_aeval_monomial_le {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]
    {n c : ℕ} (q : Fin n → MvPolynomial (Fin c) S) (hq : ∀ m, (q m).totalDegree ≤ 1)
    (s : Fin n →₀ ℕ) (a : K) :
    (MvPolynomial.aeval q (monomial s a)).totalDegree ≤ s.degree := by
  have h1 : (MvPolynomial.aeval q (monomial s (1 : K))).totalDegree ≤ s.degree := by
    induction s using Finsupp.induction_linear with
    | zero =>
      rw [monomial_zero', map_one, map_one, totalDegree_one, map_zero]
    | add s₁ s₂ ih₁ ih₂ =>
      have hm : (monomial (s₁ + s₂) (1 : K) : MvPolynomial (Fin n) K) =
          monomial s₁ 1 * monomial s₂ 1 := by rw [monomial_mul, mul_one]
      rw [hm, map_mul, map_add]
      exact le_trans (totalDegree_mul _ _) (Nat.add_le_add ih₁ ih₂)
    | single m k =>
      have hm : (monomial (Finsupp.single m k) (1 : K) : MvPolynomial (Fin n) K) = X m ^ k := by
        rw [X_pow_eq_monomial]
      rw [hm, map_pow, aeval_X, Finsupp.degree_single]
      exact le_trans (totalDegree_pow _ _) (by simpa using Nat.mul_le_mul_left k (hq m))
  have ha : (monomial s a : MvPolynomial (Fin n) K) = C a * monomial s 1 := by
    rw [C_mul_monomial, mul_one]
  rw [ha, map_mul, aeval_C]
  exact le_trans (totalDegree_mul _ _) (by simpa [totalDegree_C] using h1)

lemma totalDegree_aeval_le {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]
    {n c : ℕ} (q : Fin n → MvPolynomial (Fin c) S) (hq : ∀ m, (q m).totalDegree ≤ 1)
    (p : MvPolynomial (Fin n) K) :
    (MvPolynomial.aeval q p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine le_trans (totalDegree_finsetSum _ _) ?_
  refine Finset.sup_le fun s hs => ?_
  exact le_trans (totalDegree_aeval_monomial_le q hq s (p.coeff s)) (MvPolynomial.le_totalDegree hs)

lemma degLt_aeval_add_C_sub_monomial {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]
    {n c : ℕ} (L : Fin n → MvPolynomial (Fin c) S) (hL : ∀ m, (L m).totalDegree ≤ 1)
    (c_vec : Fin n → S) (s : Fin n →₀ ℕ) (a : K) :
    degLt (MvPolynomial.aeval (fun m => L m + C (c_vec m)) (monomial s a) -
      MvPolynomial.aeval L (monomial s a)) s.degree := by
  have hq : ∀ m, (L m + C (c_vec m)).totalDegree ≤ 1 := fun m =>
    le_trans (totalDegree_add _ _) (max_le (hL m) (by simp [totalDegree_C]))
  have h1 : degLt (MvPolynomial.aeval (fun m => L m + C (c_vec m)) (monomial s (1 : K)) -
      MvPolynomial.aeval L (monomial s (1 : K))) s.degree := by
    induction s using Finsupp.induction_linear with
    | zero =>
      rw [monomial_zero', map_one, map_one, map_one, sub_self]
      exact degLt_zero _
    | add s₁ s₂ ih₁ ih₂ =>
      have hm : (monomial (s₁ + s₂) (1 : K) : MvPolynomial (Fin n) K) =
          monomial s₁ 1 * monomial s₂ 1 := by rw [monomial_mul, mul_one]
      rw [hm, map_mul, map_mul, map_add]
      set u₁ := MvPolynomial.aeval (fun m => L m + C (c_vec m)) (monomial s₁ (1 : K))
      set u₂ := MvPolynomial.aeval (fun m => L m + C (c_vec m)) (monomial s₂ (1 : K))
      set v₁ := MvPolynomial.aeval L (monomial s₁ (1 : K))
      set v₂ := MvPolynomial.aeval L (monomial s₂ (1 : K))
      have hsplit : u₁ * u₂ - v₁ * v₂ = (u₁ - v₁) * u₂ + v₁ * (u₂ - v₂) := by ring
      rw [hsplit]
      exact degLt_add
        (degLt_mul_left ih₁ (totalDegree_aeval_monomial_le _ hq s₂ 1))
        (degLt_mul_right (totalDegree_aeval_monomial_le _ hL s₁ 1) ih₂)
    | single m k =>
      have hm : (monomial (Finsupp.single m k) (1 : K) : MvPolynomial (Fin n) K) = X m ^ k := by
        rw [X_pow_eq_monomial]
      rw [hm, map_pow, map_pow, aeval_X, aeval_X, Finsupp.degree_single]
      clear hm
      induction k with
      | zero => simp [degLt_zero]
      | succ k ihk =>
        rw [pow_succ, pow_succ]
        have hsplit : (L m + C (c_vec m)) ^ k * (L m + C (c_vec m)) - L m ^ k * L m =
            ((L m + C (c_vec m)) ^ k - L m ^ k) * (L m + C (c_vec m)) +
              L m ^ k * ((L m + C (c_vec m)) - L m) := by ring
        rw [hsplit]
        have hpow_L : (L m ^ k).totalDegree ≤ k :=
          le_trans (totalDegree_pow _ _) (by simpa using Nat.mul_le_mul_left k (hL m))
        have hdiff1 : degLt ((L m + C (c_vec m)) - L m) 1 := by
          rw [add_sub_cancel_left]; exact degLt_C _ Nat.one_pos
        exact degLt_add (degLt_mul_left ihk (hq m)) (degLt_mul_right hpow_L hdiff1)
  have ha : (monomial s a : MvPolynomial (Fin n) K) = C a * monomial s 1 := by
    rw [C_mul_monomial, mul_one]
  rw [ha, map_mul, map_mul, aeval_C, aeval_C, ← mul_sub]
  have hC0 : ((algebraMap K (MvPolynomial (Fin c) S)) a).totalDegree ≤ 0 := by
    change (C (algebraMap K S a) : MvPolynomial (Fin c) S).totalDegree ≤ 0
    simp [totalDegree_C]
  simpa [zero_add] using degLt_mul_right hC0 h1

lemma degLt_aeval_add_C_sub_leadForm {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]
    {n c : ℕ} (L : Fin n → MvPolynomial (Fin c) S) (hL : ∀ m, (L m).totalDegree ≤ 1)
    (c_vec : Fin n → S) (p : MvPolynomial (Fin n) K) :
    degLt (MvPolynomial.aeval (fun m => L m + C (c_vec m)) p -
      MvPolynomial.aeval L (MvPolynomial.homogeneousComponent p.totalDegree p)) p.totalDegree := by
  let lf := MvPolynomial.homogeneousComponent p.totalDegree p
  have hq : ∀ m, (L m + C (c_vec m)).totalDegree ≤ 1 := fun m =>
    le_trans (totalDegree_add _ _) (max_le (hL m) (by simp [totalDegree_C]))
  have hsplit : MvPolynomial.aeval (fun m => L m + C (c_vec m)) p - MvPolynomial.aeval L lf =
      (MvPolynomial.aeval (fun m => L m + C (c_vec m)) lf - MvPolynomial.aeval L lf) +
        MvPolynomial.aeval (fun m => L m + C (c_vec m)) (p - lf) := by
    rw [map_sub]; ring
  rw [hsplit]
  refine degLt_add ?_ ?_
  · rw [lf.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine degLt_sum _ _ _ fun s hs => ?_
    have hdeg : s.degree = p.totalDegree := by
      have hc := MvPolynomial.mem_support_iff.mp hs
      rw [MvPolynomial.coeff_homogeneousComponent] at hc
      by_contra hne; rw [if_neg hne] at hc; exact hc rfl
    rw [← hdeg]
    exact degLt_aeval_add_C_sub_monomial L hL c_vec s (lf.coeff s)
  · by_cases hpos : 0 < p.totalDegree
    · apply degLt_of_totalDegree_lt
      refine lt_of_le_of_lt (totalDegree_aeval_le _ hq (p - lf)) ?_
      rw [MvPolynomial.totalDegree, Finset.sup_lt_iff hpos]
      intro s hs
      have hc := MvPolynomial.mem_support_iff.mp hs
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_homogeneousComponent] at hc
      by_cases hd : s.degree = p.totalDegree
      · rw [if_pos hd, sub_self] at hc; exact absurd rfl hc
      · rw [if_neg hd, sub_zero] at hc
        exact lt_of_le_of_ne (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)) hd
    · have hp0 : p.totalDegree = 0 := Nat.eq_zero_of_not_pos hpos
      have hplf : p - lf = 0 := by
        ext s
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_zero,
          MvPolynomial.coeff_homogeneousComponent]
        by_cases hs : s ∈ p.support
        · have hd : s.degree = p.totalDegree := by
            have hle : s.degree ≤ 0 := hp0 ▸ MvPolynomial.le_totalDegree hs
            rw [hp0]; omega
          rw [if_pos hd, sub_self]
        · rw [MvPolynomial.notMem_support_iff.mp hs]
          split_ifs <;> simp
      rw [hplf, map_zero]
      exact degLt_zero _

/-! ### 6B: `AlgebraicIndependent` from `d ≤ trdeg` and `IsAlgebraic` over `Fin d` generators -/

lemma algebraicIndependent_of_le_trdeg_of_isAlgebraic {F A : Type} [Field F] [CommRing A]
    [IsDomain A] [Algebra F A] {d : ℕ} (g : Fin d → A)
    (htr : (d : Cardinal) ≤ Algebra.trdeg F A)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range g)) A) :
    AlgebraicIndependent F g := by
  classical
  by_contra hnot
  rw [AlgebraicIndependent, injective_iff_map_eq_zero] at hnot
  push Not at hnot
  have hex : ∃ m : ℕ, ∃ p : MvPolynomial (Fin d) F,
      p ≠ 0 ∧ MvPolynomial.aeval g p = 0 ∧ p.vars.card = m := by
    obtain ⟨p, hp0, hpne⟩ := hnot
    exact ⟨p.vars.card, p, hpne, hp0, rfl⟩
  let m₀ := Nat.find hex
  obtain ⟨p, hpne, hpev, hpcard⟩ := Nat.find_spec hex
  have hmin : ∀ q : MvPolynomial (Fin d) F, q ≠ 0 → MvPolynomial.aeval g q = 0 →
      m₀ ≤ q.vars.card := fun q hqne hqev => Nat.find_min' hex ⟨q, hqne, hqev, rfl⟩
  have hvars_ne : p.vars.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hpC : p = C (p.coeff 0) := by
      ext s
      rw [MvPolynomial.coeff_C]
      by_cases hs : s = 0
      · subst hs; simp
      · rw [if_neg (Ne.symm hs)]
        by_contra hne
        have hmem : s ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
        obtain ⟨k, hk⟩ : ∃ k : Fin d, s k ≠ 0 := by
          by_contra hall; push Not at hall; exact hs (Finsupp.ext hall)
        have hkv : k ∈ p.vars :=
          (MvPolynomial.mem_vars_iff_mem_support k).mpr ⟨s, hmem, Finsupp.mem_support_iff.mpr hk⟩
        rw [hempty] at hkv; simp at hkv
    rw [hpC, aeval_C] at hpev
    have hc0 : p.coeff 0 = 0 := (algebraMap F A).injective (by rwa [map_zero])
    exact hpne (by rw [hpC, hc0, map_zero])
  obtain ⟨k₀, hk₀⟩ := hvars_ne
  obtain ⟨s₀, hs₀_mem, hs₀_pos⟩ := (MvPolynomial.mem_vars_iff_mem_support k₀).mp hk₀
  have hs₀_ne : s₀ k₀ ≠ 0 := Finsupp.mem_support_iff.mp hs₀_pos
  -- Build subalgebra B generated by g k for k ≠ k₀
  let idx := { k : Fin d // k ≠ k₀ }
  let B : Subalgebra F A := Algebra.adjoin F (Set.range fun k : idx => g k.1)
  let ev : MvPolynomial (Fin d) F →ₐ[F] Polynomial B :=
    MvPolynomial.aeval fun k : Fin d =>
      if h : k = k₀ then Polynomial.X
      else Polynomial.C ⟨g k, Algebra.subset_adjoin ⟨⟨k, h⟩, rfl⟩⟩
  have hev_eval : Polynomial.aeval (g k₀) (ev p) = MvPolynomial.aeval g p := by
    have hcomp : ((Polynomial.aeval (g k₀)).restrictScalars F).comp ev = MvPolynomial.aeval g := by
      apply MvPolynomial.algHom_ext
      intro k
      simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', ev, aeval_X]
      split_ifs with h
      · subst h; simp
      · simp
    exact AlgHom.congr_fun hcomp p
  -- Extract coefficient of X^(s₀ k₀) in ev p
  let deg₀ := s₀ k₀
  let q_of : ℕ → MvPolynomial (Fin d) F := fun i =>
    ∑ s ∈ p.support.filter (fun s => s k₀ = i), monomial (s - Finsupp.single k₀ i) (p.coeff s)
  have hq_vars : ∀ i, (q_of i).vars ⊆ p.vars.erase k₀ := by
    intro i k hk
    obtain ⟨t, ht_mem, htk⟩ := (MvPolynomial.mem_vars_iff_mem_support k).mp hk
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at ht_mem
    obtain ⟨s, hs_filt, hsc⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht_mem
    rw [Finset.mem_filter] at hs_filt
    rw [MvPolynomial.coeff_monomial] at hsc
    split_ifs at hsc with hts
    · subst hts
      have htk' : (s - Finsupp.single k₀ i) k ≠ 0 := Finsupp.mem_support_iff.mp htk
      have hkne : k ≠ k₀ := by
        intro heq; subst heq
        simp [Finsupp.tsub_apply, hs_filt.2] at htk'
      refine Finset.mem_erase.mpr
        ⟨hkne, (MvPolynomial.mem_vars_iff_mem_support k).mpr ⟨s, hs_filt.1, ?_⟩⟩
      rw [Finsupp.mem_support_iff]
      simpa [Finsupp.tsub_apply, Finsupp.single_apply, hkne.symm] using htk'
    · exact absurd rfl hsc
  have hq_ev_C : ∀ i, ∃ b : B,
      ev (q_of i) = Polynomial.C b ∧ (b : A) = MvPolynomial.aeval g (q_of i) := by
    intro i
    have hmem : ∀ s ∈ p.support.filter (fun s => s k₀ = i),
        ∃ b : B, ev (monomial (s - Finsupp.single k₀ i) (p.coeff s)) = Polynomial.C b ∧
          (b : A) = MvPolynomial.aeval g (monomial (s - Finsupp.single k₀ i) (p.coeff s)) := by
      intro s hs
      rw [Finset.mem_filter] at hs
      have hprod : ∀ t : Fin d →₀ ℕ, t k₀ = 0 →
          ∃ b : B, ev (monomial t (1 : F)) = Polynomial.C b ∧
            (b : A) = MvPolynomial.aeval g (monomial t (1 : F)) := by
        intro t ht0
        induction t using Finsupp.induction_linear with
        | zero => exact ⟨1, by simp, by simp⟩
        | add t₁ t₂ ih₁ ih₂ =>
          have h1 : t₁ k₀ = 0 := by have := Finsupp.add_apply t₁ t₂ k₀; omega
          have h2 : t₂ k₀ = 0 := by have := Finsupp.add_apply t₁ t₂ k₀; omega
          obtain ⟨b₁, hb₁, hba₁⟩ := ih₁ h1
          obtain ⟨b₂, hb₂, hba₂⟩ := ih₂ h2
          have hm : (monomial (t₁ + t₂) (1 : F) : MvPolynomial (Fin d) F) =
              monomial t₁ 1 * monomial t₂ 1 := by rw [monomial_mul, mul_one]
          refine ⟨b₁ * b₂, ?_, ?_⟩
          · rw [hm, map_mul, hb₁, hb₂, map_mul]
          · rw [hm, map_mul, ← hba₁, ← hba₂]; rfl
        | single k r =>
          by_cases hk : k = k₀
          · subst hk
            have hr0 : r = 0 := by simpa [Finsupp.single_apply] using ht0
            subst hr0; exact ⟨1, by simp, by simp⟩
          · have hm : (monomial (Finsupp.single k r) (1 : F) : MvPolynomial (Fin d) F) = X k ^ r :=
              X_pow_eq_monomial.symm
            refine ⟨⟨g k, Algebra.subset_adjoin ⟨⟨k, hk⟩, rfl⟩⟩ ^ r, ?_, ?_⟩
            · rw [hm, map_pow]
              change (MvPolynomial.aeval _ (X k)) ^ r = _
              rw [aeval_X, dif_neg hk, map_pow]
            · rw [hm, map_pow, aeval_X]; simp
      have ht0 : (s - Finsupp.single k₀ i) k₀ = 0 := by
        simp [Finsupp.tsub_apply, hs.2]
      obtain ⟨b, hb, hba⟩ := hprod _ ht0
      have hm : (monomial (s - Finsupp.single k₀ i) (p.coeff s) : MvPolynomial (Fin d) F) =
          C (p.coeff s) * monomial (s - Finsupp.single k₀ i) 1 := by rw [C_mul_monomial, mul_one]
      refine ⟨algebraMap F B (p.coeff s) * b, ?_, ?_⟩
      · rw [hm, map_mul, aeval_C, hb, map_mul]; rfl
      · rw [hm, map_mul, aeval_C, ← hba]; rfl
    choose bf hbf1 hbf2 using hmem
    refine ⟨∑ s ∈ (p.support.filter (fun s => s k₀ = i)).attach, bf s.1 s.2, ?_, ?_⟩
    · rw [map_sum, map_sum, ← Finset.sum_attach (p.support.filter (fun s => s k₀ = i))]
      refine Finset.sum_congr rfl fun s _ => hbf1 s.1 s.2
    · rw [map_sum, AddSubmonoidClass.coe_finsetSum,
        ← Finset.sum_attach (p.support.filter (fun s => s k₀ = i))]
      refine Finset.sum_congr rfl fun s _ => hbf2 s.1 s.2
  have hp_decomp : p = ∑ i ∈ p.support.image (fun s => s k₀), q_of i * X k₀ ^ i := by
    conv_lhs =>
      rw [p.as_sum, ← Finset.sum_fiberwise_of_maps_to (s := p.support)
        (t := p.support.image (fun s => s k₀)) (g := fun s => s k₀)
        (fun s hs => Finset.mem_image_of_mem _ hs)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_filter] at hs
    rw [X_pow_eq_monomial, monomial_mul, mul_one]
    refine congrArg (fun u => monomial u (p.coeff s)) ?_
    ext k
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hk : k₀ = k
    · subst hk; simp only [↓reduceIte, hs.2]; omega
    · simp [hk]
  have hqdeg_ne : q_of deg₀ ≠ 0 := by
    intro h0
    have hc := congrArg (MvPolynomial.coeff (s₀ - Finsupp.single k₀ deg₀)) h0
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc
    simp_rw [MvPolynomial.coeff_monomial] at hc
    rw [Finset.sum_eq_single s₀] at hc
    · rw [if_pos rfl] at hc
      exact MvPolynomial.mem_support_iff.mp hs₀_mem hc
    · intro s hs hne
      rw [Finset.mem_filter] at hs
      rw [if_neg]
      intro heq
      apply hne
      ext k
      have hk := DFunLike.congr_fun heq k
      simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hk
      by_cases hkk : k₀ = k
      · subst hkk; exact hs.2
      · simpa [hkk] using hk
    · intro hnotmem
      exact absurd (Finset.mem_filter.mpr ⟨hs₀_mem, rfl⟩ :
        s₀ ∈ p.support.filter (fun s => s k₀ = deg₀)) hnotmem
  have hqdeg_card : (q_of deg₀).vars.card < m₀ := by
    change (q_of deg₀).vars.card < Nat.find hex
    rw [← hpcard]
    exact lt_of_le_of_lt (Finset.card_le_card (hq_vars deg₀)) (Finset.card_erase_lt_of_mem hk₀)
  have hqdeg_ev_ne : MvPolynomial.aeval g (q_of deg₀) ≠ 0 := by
    intro h0
    have := hmin (q_of deg₀) hqdeg_ne h0
    omega
  have hev_p_ne : ev p ≠ 0 := by
    intro h0
    obtain ⟨b₀, hb₀1, hb₀2⟩ := hq_ev_C deg₀
    have hc := congrArg (fun u => Polynomial.coeff u deg₀) h0
    rw [Polynomial.coeff_zero, hp_decomp, map_sum, Polynomial.finsetSum_coeff] at hc
    have hterm : ∀ i ∈ p.support.image (fun s => s k₀),
        (ev (q_of i * X k₀ ^ i)).coeff deg₀ = if deg₀ = i then b₀ else 0 := by
      intro i _
      obtain ⟨bi, hbi1, _⟩ := hq_ev_C i
      rw [map_mul, map_pow, hbi1]
      have hXk : ev (X k₀) = Polynomial.X := by simp [ev]
      rw [hXk, Polynomial.coeff_C_mul_X_pow]
      split_ifs with hi
      · subst hi
        exact Polynomial.C_inj.mp (hbi1.symm.trans hb₀1)
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq] at hc
    rw [if_pos (Finset.mem_image.mpr ⟨s₀, hs₀_mem, rfl⟩)] at hc
    rw [hc, ZeroMemClass.coe_zero] at hb₀2
    exact hqdeg_ev_ne hb₀2.symm
  have halg_k₀ : IsAlgebraic B (g k₀) :=
    ⟨ev p, hev_p_ne, by rw [hev_eval, hpev]⟩
  have hB_le : B ≤ Algebra.adjoin F (Set.range g) :=
    Algebra.adjoin_mono (by rintro _ ⟨k, rfl⟩; exact ⟨k.1, rfl⟩)
  -- Show Algebra.adjoin F (Set.range g) is algebraic over B
  have hadj_alg : ∀ x ∈ Algebra.adjoin F (Set.range g), IsAlgebraic B x := by
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, rfl⟩
      by_cases hk : k = k₀
      · subst hk; exact halg_k₀
      · exact isAlgebraic_algebraMap (⟨g k, Algebra.subset_adjoin ⟨⟨k, hk⟩, rfl⟩⟩ : B)
    · intro r; exact isAlgebraic_algebraMap (algebraMap F B r)
    · intro x y _ _ hx hy; exact hx.add hy
    · intro x y _ _ hx hy; exact hx.mul hy
  have hA_alg_B : Algebra.IsAlgebraic B A := by
    let C_sub := Algebra.adjoin F (Set.range g)
    let : Algebra B C_sub := (Subalgebra.inclusion hB_le).toAlgebra
    have : IsScalarTower B C_sub A := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.IsAlgebraic B C_sub := by
      refine ⟨fun x => ?_⟩
      obtain ⟨P, hP0, hPx⟩ := hadj_alg x.1 x.2
      refine ⟨P, hP0, ?_⟩
      have hval : (Polynomial.aeval x P : A) = Polynomial.aeval (x : A) P := by
        let ιC : C_sub →ₐ[B] A :=
          { toRingHom := (Subalgebra.val C_sub).toRingHom
            commutes' := fun _ => rfl }
        exact (Polynomial.aeval_algHom_apply ιC x P).symm
      exact Subtype.ext (hval.trans hPx)
    exact Algebra.IsAlgebraic.trans B C_sub A
  have htr_le : Algebra.trdeg F A ≤ #(Set.range fun k : idx => g k.1) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk F (A := A) (Set.range fun k : idx => g k.1)
  have hcard_le : #(Set.range fun k : idx => g k.1) ≤ #idx := Cardinal.mk_range_le
  have hcard_idx : #idx = ((d - 1 : ℕ) : Cardinal) := by
    rw [Cardinal.mk_fintype, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun hd0 => Fin.elim0 (hd0 ▸ k₀))
  have hcontra : (d : Cardinal) ≤ ((d - 1 : ℕ) : Cardinal) :=
    le_trans htr (le_trans htr_le (le_trans hcard_le (le_of_eq hcard_idx)))
  have hnat : d ≤ d - 1 := Nat.cast_le.mp hcontra
  omega

/-! ### 6C: `pderiv` compatibility with `eBy`, `D` chain rule, and `d < n` -/

noncomputable def finSumEquiv {n d c : ℕ} (hcd : c + d = n) : Fin c ⊕ Fin d ≃ Fin n :=
  finSumFinEquiv.trans (finCongr hcd)

noncomputable def eByEquiv (F : Type*) [CommRing F] {n d c : ℕ} (hcd : c + d = n) :
    MvPolynomial (Fin n) F ≃ₐ[F] MvPolynomial (Fin c) (MvPolynomial (Fin d) F) :=
  (MvPolynomial.renameEquiv F (finSumEquiv hcd).symm).trans
    (MvPolynomial.sumAlgEquiv F (Fin c) (Fin d))

lemma finSumEquiv_inl {n d c : ℕ} (hcd : c + d = n) (j : Fin c) :
    finSumEquiv hcd (Sum.inl j) = Fin.castLE (by omega) j := by
  ext; simp [finSumEquiv]

lemma eByEquiv_X_inl (F : Type*) [CommRing F] {n d c : ℕ} (hcd : c + d = n) (j : Fin c) :
    eByEquiv F hcd (X (Fin.castLE (by omega) j)) = X j := by
  rw [← finSumEquiv_inl hcd j]
  simp [eByEquiv, MvPolynomial.sumAlgEquiv_X_inl]

lemma eByEquiv_X_inr (F : Type*) [CommRing F] {n d c : ℕ} (hcd : c + d = n) (k : Fin d) :
    eByEquiv F hcd (X (finSumEquiv hcd (Sum.inr k))) = C (X k) := by
  simp [eByEquiv, MvPolynomial.sumAlgEquiv_X_inr]

lemma pderiv_eByEquiv (F : Type*) [CommRing F] {n d c : ℕ} (hcd : c + d = n)
    (j : Fin c) (q : MvPolynomial (Fin n) F) :
    MvPolynomial.pderiv j (eByEquiv F hcd q) =
      eByEquiv F hcd (MvPolynomial.pderiv (Fin.castLE (by omega) j) q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    have hC : eByEquiv F hcd (C a) = C (C a) := by
      simp [eByEquiv, MvPolynomial.sumAlgEquiv_C_inl]
    rw [hC, pderiv_C, pderiv_C, map_zero]
  | add q₁ q₂ hq₁ hq₂ =>
    rw [map_add, map_add, hq₁, hq₂, map_add, map_add]
  | mul_X q₁ m hq₁ =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hq₁]
    refine congrArg
      (· + eByEquiv F hcd (X m) *
        eByEquiv F hcd (MvPolynomial.pderiv (Fin.castLE (by omega) j) q₁))
      (congrArg (eByEquiv F hcd q₁ * ·) ?_)
    rcases (finSumEquiv hcd).surjective m with ⟨j' | k', rfl⟩
    · rw [finSumEquiv_inl, eByEquiv_X_inl, pderiv_X, pderiv_X]
      by_cases hjj : j' = j
      · subst hjj; rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
      · have hne : Fin.castLE (by omega : c ≤ n) j' ≠ Fin.castLE (by omega) j :=
          fun h => hjj (Fin.castLE_injective _ h)
        rw [Pi.single_eq_of_ne hjj, Pi.single_eq_of_ne hne, map_zero]
    · rw [eByEquiv_X_inr, pderiv_C]
      have hne : finSumEquiv hcd (Sum.inr k') ≠ Fin.castLE (by omega) j := by
        rw [← finSumEquiv_inl hcd j]
        exact (finSumEquiv hcd).injective.ne (by simp)
      rw [pderiv_X, Pi.single_eq_of_ne hne, map_zero]

lemma kaehlerD_chain_rule {K' : Type} [Field K'] {c d : ℕ}
    {A₁ : Type} [CommRing A₁] [IsDomain A₁] [Algebra (MvPolynomial (Fin d) K') A₁]
    (mk₁ : MvPolynomial (Fin c) (MvPolynomial (Fin d) K') →ₐ[MvPolynomial (Fin d) K'] A₁)
    [Algebra (FractionRing (MvPolynomial (Fin d) K')) (FractionRing A₁)]
    [IsScalarTower (MvPolynomial (Fin d) K') (FractionRing (MvPolynomial (Fin d) K'))
      (FractionRing A₁)]
    [IsScalarTower (MvPolynomial (Fin d) K') A₁ (FractionRing A₁)]
    (g : MvPolynomial (Fin c) (MvPolynomial (Fin d) K')) :
    let S' := MvPolynomial (Fin d) K'
    let L' := FractionRing S'
    let K₁ := FractionRing A₁
    let ι₁ := algebraMap A₁ K₁
    KaehlerDifferential.D L' K₁ (ι₁ (mk₁ g)) =
      ∑ j : Fin c,
        ι₁ (mk₁ (MvPolynomial.pderiv j g)) •
          KaehlerDifferential.D L' K₁ (ι₁ (mk₁ (X j))) := by
  intro S' L' K₁ ι₁
  let D := KaehlerDifferential.D L' K₁
  induction g using MvPolynomial.induction_on with
  | C s =>
    have hs : ι₁ (mk₁ (C s)) = algebraMap L' K₁ (algebraMap S' L' s) := by
      rw [← IsScalarTower.algebraMap_apply S' L' K₁ s, IsScalarTower.algebraMap_apply S' A₁ K₁ s]
      exact congrArg ι₁ (mk₁.commutes s)
    change D (ι₁ (mk₁ (C s))) = _
    rw [hs, Derivation.map_algebraMap]
    simp
  | add g₁ g₂ hg₁ hg₂ =>
    change D (ι₁ (mk₁ (g₁ + g₂))) = _
    rw [map_add, map_add, map_add, hg₁, hg₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [map_add, map_add, map_add, add_smul]
  | mul_X g₁ k hg₁ =>
    change D (ι₁ (mk₁ (g₁ * X k))) = _
    rw [map_mul, map_mul, Derivation.leibniz, hg₁, Finset.smul_sum]
    have hsplit : ∑ j : Fin c,
        ι₁ (mk₁ (MvPolynomial.pderiv j (g₁ * X k))) • D (ι₁ (mk₁ (X j))) =
        (∑ j : Fin c,
          ι₁ (mk₁ (g₁ * MvPolynomial.pderiv j (X k))) • D (ι₁ (mk₁ (X j)))) +
        (∑ j : Fin c,
          ι₁ (mk₁ (X k * MvPolynomial.pderiv j g₁)) • D (ι₁ (mk₁ (X j)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_add, add_smul]
    rw [hsplit]
    congr 1
    · rw [Finset.sum_eq_single k]
      · rw [pderiv_X, Pi.single_eq_same, mul_one]
      · intro j _ hjk
        rw [pderiv_X, Pi.single_eq_of_ne (Ne.symm hjk), mul_zero, map_zero, map_zero, zero_smul]
      · intro h; exact absurd (Finset.mem_univ k) h
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, mul_smul]

lemma dim_lt_n_of_prime_ne_same_dim {K : Type} [Field K] {n d : ℕ}
    (I₁ I₂ : Ideal (MvPolynomial (Fin n) K)) [I₁.IsPrime] [I₂.IsPrime]
    (hne : I₁ ≠ I₂)
    (hd1 : ringKrullDim (MvPolynomial (Fin n) K ⧸ I₁) = (d : WithBot ℕ∞))
    (hd2 : ringKrullDim (MvPolynomial (Fin n) K ⧸ I₂) = (d : WithBot ℕ∞))
    (hdn : d ≤ n) : d < n := by
  by_contra hnot
  have heq : d = n := by omega
  subst d
  have hbot : ∀ I : Ideal (MvPolynomial (Fin n) K), [I.IsPrime] →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ I) = (n : WithBot ℕ∞) → I = ⊥ := by
    intro I _ hI
    by_contra hI_ne
    have hex : ∃ x ∈ I, x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hI_ne (le_antisymm (fun x hx => (Ideal.mem_bot).mpr (hall x hx)) bot_le)
    obtain ⟨x, hxI, hx0⟩ := hex
    have hstep := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective
      (mem_nonZeroDivisors_of_ne_zero hx0)
      ((Ideal.Quotient.eq_zero_iff_mem).mpr hxI)
    have hdimR : ringKrullDim (MvPolynomial (Fin n) K) = (n : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
      simp
    rw [hI, hdimR] at hstep
    exact absurd hstep (by
      intro h
      have h1 : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
        simpa [Nat.cast_add] using h
      have h2 : n + 1 ≤ n := by exact_mod_cast h1
      omega)
  exact hne ((hbot I₁ hd1).trans (hbot I₂ hd2).symm)


/-! ### Final Glue: Finite projection, base injectivity, Case 2 separability, and `OMA.solution` -/

noncomputable def PhiBy {K : Type} [Field K] {n d c : ℕ} (hcd : c + d = n) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) :=
  ((eByEquiv (K' K n) hcd).toAlgHom.restrictScalars K).comp
    (((linEquiv K n).toAlgHom.restrictScalars K).comp
      (MvPolynomial.mapAlgHom (Algebra.ofId K (K' K n))))

noncomputable def JIdeal {K : Type} [Field K] {n d c : ℕ} (hcd : c + d = n)
    (I : Ideal (MvPolynomial (Fin n) K)) :
    Ideal (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n))) :=
  Ideal.map (PhiBy hcd).toRingHom I

instance JIdeal_isPrime {K : Type} [Field K] {n d c : ℕ} (hcd : c + d = n)
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime] : (JIdeal hcd I).IsPrime := by
  let mapR : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) (K' K n) :=
    MvPolynomial.mapAlgHom (Algebra.ofId K (K' K n))
  have : (Ideal.map mapR.toRingHom I).IsPrime := ideal_map_baseChange_isPrime I
  have hJ_eq : JIdeal hcd I =
      Ideal.map (((linEquiv K n).trans (eByEquiv (K' K n) hcd)).toRingEquiv :
        MvPolynomial (Fin n) (K' K n) →+*
          MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)))
        (Ideal.map mapR.toRingHom I) := by
    rw [Ideal.map_map]; rfl
  rw [hJ_eq]
  exact Ideal.map_isPrime_of_equiv ((linEquiv K n).trans (eByEquiv (K' K n) hcd)).toRingEquiv

lemma det_smul_eq_zero_of_mul_smul_eq_zero {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] {c : ℕ} (M : Matrix (Fin c) (Fin c) K) (v : Fin c → V)
    (h : ∀ i : Fin c, ∑ j : Fin c, M i j • v j = 0) (k : Fin c) :
    M.det • v k = 0 := by
  have hsum : ∑ i : Fin c, M.adjugate k i • (∑ j : Fin c, M i j • v j) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [h i, smul_zero]
  have hswap : ∑ i : Fin c, M.adjugate k i • (∑ j : Fin c, M i j • v j) =
      ∑ j : Fin c, (∑ i : Fin c, M.adjugate k i * M i j) • v j := by
    simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  rw [hswap] at hsum
  have hent : ∀ j : Fin c, (∑ i : Fin c, M.adjugate k i * M i j) = if k = j then M.det else 0 := by
    intro j
    have := congrArg (fun N : Matrix (Fin c) (Fin c) K => N k j) (Matrix.adjugate_mul M)
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp_rw [hent] at hsum
  simpa using hsum

lemma module_finite_By_quot_J₁ {K : Type} [Field K] {n d c : ℕ} (hcd : c + d = n)
    (I₁ : Ideal (MvPolynomial (Fin n) K)) [I₁.IsPrime]
    (htr1 : Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ I₁) = (d : Cardinal)) :
    Module.Finite (MvPolynomial (Fin d) (K' K n))
      (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁) := by
  classical
  let R := MvPolynomial (Fin n) K
  let S' := MvPolynomial (Fin d) (K' K n)
  let By := MvPolynomial (Fin c) S'
  have hc : c ≤ n := by omega
  let PVc := MvPolynomial (Fin n × Fin c) K
  let Kc := FractionRing PVc
  let Tc := MvPolynomial (Fin c) Kc
  let Ψ : R →ₐ[K] Tc :=
    MvPolynomial.aeval fun m : Fin n =>
      ∑ j : Fin c, C (algebraMap PVc Kc (MvPolynomial.X (m, j))) * X j
  let renVc : PVc →+* PV K n :=
    (MvPolynomial.rename fun p : Fin n × Fin c => (p.1, Fin.castLE hc p.2)).toRingHom
  have hren_inj : Function.Injective renVc :=
    MvPolynomial.rename_injective _ fun p q h =>
      Prod.ext (Prod.mk.inj h).1 (Fin.castLE_injective hc (Prod.mk.inj h).2)
  have hιKc_inj : Function.Injective ((algebraMap (PV K n) (K' K n)).comp renVc) :=
    (IsFractionRing.injective (PV K n) (K' K n)).comp hren_inj
  let ιKc : Kc →+* K' K n := IsFractionRing.lift hιKc_inj
  let mapTc : Tc →+* By := MvPolynomial.map ((C : K' K n →+* S').comp ιKc)
  let L : Fin n → By := fun m => mapTc (Ψ (X m))
  let c_vec : Fin n → S' := fun m =>
    ∑ k : Fin d, C (genMat K n m (finSumEquiv hcd (Sum.inr k))) * X k
  have hL_eq : ∀ m : Fin n,
      L m = ∑ j : Fin c, C (C (genMat K n m (Fin.castLE hc j))) * X j := by
    intro m
    change mapTc (MvPolynomial.aeval _ (X m)) = _
    rw [aeval_X, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X, RingHom.comp_apply]
    congr 2
    change C (IsFractionRing.lift hιKc_inj (algebraMap PVc Kc (MvPolynomial.X (m, j)))) = _
    rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply]
    change C (algebraMap (PV K n) (K' K n) (MvPolynomial.rename _ (X (m, j)))) =
      C (algebraMap (PV K n) (K' K n) (X (m, Fin.castLE hc j)))
    rw [MvPolynomial.rename_X]
  have hL_deg : ∀ m : Fin n, (L m).totalDegree ≤ 1 := by
    intro m
    rw [hL_eq m]
    refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun j _ => ?_)
    refine le_trans (totalDegree_mul _ _) ?_
    simp [totalDegree_C, totalDegree_X]
  have hΦ_X : ∀ m : Fin n, PhiBy hcd (X m) = L m + C (c_vec m) := by
    intro m
    have h1 : PhiBy hcd (X m) = eByEquiv (K' K n) hcd (linEquiv K n (X m)) := by
      simp [PhiBy]
    rw [h1, linEquiv_X, map_sum]
    rw [← Equiv.sum_comp (finSumEquiv hcd), Fintype.sum_sum_type]
    rw [hL_eq m, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [finSumEquiv_inl hcd j, map_mul, eByEquiv_X_inl]
      have hC : eByEquiv (K' K n) hcd (C (genMat K n m (Fin.castLE hc j))) =
          C (C (genMat K n m (Fin.castLE hc j))) := by
        simp [eByEquiv, MvPolynomial.sumAlgEquiv_C_inl]
      rw [hC]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, eByEquiv_X_inr, map_mul]
      have hC : eByEquiv (K' K n) hcd (C (genMat K n m (finSumEquiv hcd (Sum.inr k)))) =
          C (C (genMat K n m (finSumEquiv hcd (Sum.inr k)))) := by
        simp [eByEquiv, MvPolynomial.sumAlgEquiv_C_inl]
      rw [hC]
  have hΦ_aeval : ∀ p : R, PhiBy hcd p = MvPolynomial.aeval (fun m => L m + C (c_vec m)) p := by
    have hcomp : PhiBy hcd = MvPolynomial.aeval (fun m => L m + C (c_vec m)) := by
      apply MvPolynomial.algHom_ext
      intro m
      rw [aeval_X, hΦ_X m]
    intro p; exact AlgHom.congr_fun hcomp p
  have hmapTc_Ψ : ∀ p : R, mapTc (Ψ p) = MvPolynomial.aeval L p := by
    have hcomp : mapTc.comp Ψ.toRingHom = (MvPolynomial.aeval L).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C,
          mapTc]
        have hΨC : Ψ (C a) = C (algebraMap PVc Kc (C a)) := by
          change MvPolynomial.aeval _ (C a) = _
          rw [aeval_C]; rfl
        rw [hΨC, MvPolynomial.map_C, RingHom.comp_apply]
        change C (C (IsFractionRing.lift hιKc_inj (algebraMap PVc Kc (C a)))) = _
        rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply]
        change C (C (algebraMap (PV K n) (K' K n) (MvPolynomial.rename _ (C a)))) = _
        rw [MvPolynomial.rename_C]; rfl
      · intro m
        simp [L]
    intro p; exact RingHom.congr_fun hcomp p
  refine module_finite_of_power_mod_lt (JIdeal hcd I₁) fun r => ?_
  obtain ⟨N, t, a, hN_pos, htI₁, ha_hom, hXr⟩ :=
    generic_linear_power_in_leadForm hcd I₁
      (fun ξ hξ => trdeg_le_of_vanish_leadForm I₁ htr1 ξ hξ) r
  let rem : By :=
    ∑ p ∈ t, mapTc (a p) *
      (mapTc (Ψ (MvPolynomial.homogeneousComponent p.totalDegree p)) - PhiBy hcd p)
  have hrem_degLt : degLt rem N := by
    refine degLt_sum t _ N fun p hp => ?_
    have hdeg_a : (mapTc (a p)).totalDegree ≤ N - p.totalDegree := by
      refine le_trans ?_ (totalDegree_le_of_isHomogeneous (ha_hom p hp).1)
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun s hs => ?_
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hs
      exact MvPolynomial.le_totalDegree
        (MvPolynomial.mem_support_iff.mpr fun h0 => hs (by simp [h0]))
    have hdiff_lt :
        degLt (mapTc (Ψ (MvPolynomial.homogeneousComponent p.totalDegree p)) - PhiBy hcd p)
          p.totalDegree := by
      rw [hmapTc_Ψ, hΦ_aeval]
      have := degLt_neg (degLt_aeval_add_C_sub_leadForm L hL_deg c_vec p)
      simpa using this
    have hsum_deg : (N - p.totalDegree) + p.totalDegree = N :=
      Nat.sub_add_cancel (ha_hom p hp).2
    rw [← hsum_deg]
    exact degLt_mul_right hdeg_a hdiff_lt
  have hrem_deg : rem.totalDegree < N := totalDegree_lt_of_degLt hN_pos hrem_degLt
  have hmem : (X r : By) ^ N - rem ∈ JIdeal hcd I₁ := by
    have hXr_By : (X r : By) ^ N =
        ∑ p ∈ t, mapTc (a p) * mapTc (Ψ (MvPolynomial.homogeneousComponent p.totalDegree p)) := by
      have h := congrArg mapTc hXr
      rw [map_pow, map_sum] at h
      have hX : mapTc (X r) = (X r : By) := MvPolynomial.map_X _ r
      rw [hX] at h
      refine h.trans (Finset.sum_congr rfl fun p _ => map_mul mapTc _ _)
    have hsub : (X r : By) ^ N - rem = ∑ p ∈ t, mapTc (a p) * PhiBy hcd p := by
      rw [hXr_By, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hsub]
    exact Ideal.sum_mem (JIdeal hcd I₁) fun p hp =>
      Ideal.mul_mem_left (JIdeal hcd I₁) _ (Ideal.mem_map_of_mem _ (htI₁ p hp))
  exact ⟨N, rem, hN_pos, hrem_deg, hmem⟩

noncomputable def thetaByRing {K : Type} [Field K] {n d c : ℕ} (hcd : c + d = n)
    (I₁ : Ideal (MvPolynomial (Fin n) K)) [I₁.IsPrime] :
    @RingHom (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁)
      (FractionRing (MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) K ⧸ I₁)))
      (Ideal.Quotient.commRing (JIdeal hcd I₁)).toCommSemiring.toSemiring.toNonAssocSemiring _ := by
  let R' := MvPolynomial (Fin n) (K' K n)
  let By := MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n))
  let mapR : MvPolynomial (Fin n) K →ₐ[K] R' :=
    MvPolynomial.mapAlgHom (Algebra.ofId K (K' K n))
  let eBack : By →+* R' :=
    (linEquiv K n).symm.toRingHom.comp (eByEquiv (K' K n) hcd).symm.toRingHom
  let f := Ideal.Quotient.lift (JIdeal hcd I₁) ((baseChangeEval I₁).comp eBack) (by
    intro q hq
    have hback_mem : eBack q ∈ Ideal.map mapR.toRingHom I₁ := by
      have heq : Ideal.map eBack (JIdeal hcd I₁) = Ideal.map mapR.toRingHom I₁ := by
        rw [JIdeal, Ideal.map_map]
        congr 1
        apply RingHom.ext
        intro p
        simp [eBack, PhiBy, mapR]
        rfl
      rw [← heq]
      exact Ideal.mem_map_of_mem eBack hq
    rw [ker_baseChangeEval I₁] at hback_mem
    exact hback_mem)
  exact
    { toFun := f
      map_one' := map_one f
      map_mul' := map_mul f
      map_zero' := map_zero f
      map_add' := map_add f }

lemma thetaByRing_injective {K : Type} [Field K] {n d c : ℕ} (hcd : c + d = n)
    (I₁ : Ideal (MvPolynomial (Fin n) K)) [I₁.IsPrime] :
    Function.Injective (thetaByRing hcd I₁) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hker : (linEquiv K n).symm ((eByEquiv (K' K n) hcd).symm q) ∈
      RingHom.ker (baseChangeEval I₁) := hx
  rw [← ker_baseChangeEval I₁] at hker
  let eFwd : MvPolynomial (Fin n) (K' K n) →+*
      MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) :=
    (eByEquiv (K' K n) hcd).toRingHom.comp (linEquiv K n).toRingHom
  have hq_eq : q = eFwd ((linEquiv K n).symm ((eByEquiv (K' K n) hcd).symm q)) := by
    simp [eFwd]
  rw [hq_eq]
  have hmem := Ideal.mem_map_of_mem eFwd hker
  rw [Ideal.map_map] at hmem
  exact hmem

noncomputable def liftFracOfInj {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    (f : A →+* F) (hf : Function.Injective f) : FractionRing A →+* F :=
  IsFractionRing.lift hf

lemma liftFracOfInj_algebraMap {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    (f : A →+* F) (hf : Function.Injective f) (a : A) :
    liftFracOfInj f hf (algebraMap A (FractionRing A) a) = f a :=
  IsFractionRing.lift_algebraMap hf a

noncomputable def thetaFrac {K : Type} [Field K] {n d c : ℕ} (hcd : c + d = n)
    (I₁ : Ideal (MvPolynomial (Fin n) K)) [I₁.IsPrime] :
    FractionRing (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁) →+*
      FractionRing (MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) K ⧸ I₁)) :=
  liftFracOfInj (A := MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁)
    (thetaByRing hcd I₁) (thetaByRing_injective hcd I₁)

lemma thetaFrac_algebraMap {K : Type} [Field K] {n d c : ℕ} (hcd : c + d = n)
    (I₁ : Ideal (MvPolynomial (Fin n) K)) [I₁.IsPrime]
    (a : MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁) :
    thetaFrac hcd I₁
      (@algebraMap (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁)
        (FractionRing (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁))
        (Ideal.Quotient.commRing (JIdeal hcd I₁)).toCommSemiring _ _ a) =
      thetaByRing hcd I₁ a :=
  liftFracOfInj_algebraMap
    (A := MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁)
    (thetaByRing hcd I₁) (thetaByRing_injective hcd I₁) a

lemma thetaByRing_mk_PhiBy {K : Type} [Field K] {n d c : ℕ} (hcd : c + d = n)
    (I₁ : Ideal (MvPolynomial (Fin n) K)) [I₁.IsPrime] (r : MvPolynomial (Fin n) K) :
    thetaByRing hcd I₁ (Ideal.Quotient.mk (JIdeal hcd I₁) (PhiBy hcd r)) =
      algebraMap (MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) K ⧸ I₁))
        (FractionRing (MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) K ⧸ I₁)))
        (C (Ideal.Quotient.mk I₁ r)) := by
  change baseChangeEval I₁ ((linEquiv K n).symm ((eByEquiv (K' K n) hcd).symm (PhiBy hcd r))) = _
  have hcancel : (linEquiv K n).symm ((eByEquiv (K' K n) hcd).symm (PhiBy hcd r)) =
      MvPolynomial.map (algebraMap K (K' K n)) r := by
    simp [PhiBy]
  rw [hcancel]
  exact baseChangeEval_map_algebraMap I₁ r

lemma thetaByRing_algebraMap_K' {K : Type} [Field K] {n d c : ℕ} (hcd : c + d = n)
    (I₁ : Ideal (MvPolynomial (Fin n) K)) [I₁.IsPrime] (a : K' K n) :
    thetaByRing hcd I₁
      (algebraMap (K' K n)
        (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁) a) =
      baseChangeLiftK' I₁ a := by
  change baseChangeEval I₁ ((linEquiv K n).symm ((eByEquiv (K' K n) hcd).symm (C (C a)))) = _
  have h1 : (eByEquiv (K' K n) hcd).symm (C (C a)) = C a := by
    simp [eByEquiv, MvPolynomial.sumAlgEquiv_symm_C_C]
  have h2 : (linEquiv K n).symm (C a) = C a := (linEquiv K n).symm.commutes a
  rw [h1, h2, baseChangeEval_C]

lemma algebraMap_mvPoly_injective_of_trdeg_of_finite {F A : Type} [Field F] [CommRing A]
    [IsDomain A] [Algebra F A] {d : ℕ} [Algebra (MvPolynomial (Fin d) F) A]
    [IsScalarTower F (MvPolynomial (Fin d) F) A]
    (htr_ge : (d : Cardinal) ≤ Algebra.trdeg F A)
    (hfin : Module.Finite (MvPolynomial (Fin d) F) A) :
    Function.Injective (algebraMap (MvPolynomial (Fin d) F) A) := by
  let S := MvPolynomial (Fin d) F
  let g : Fin d → A := fun k => algebraMap S A (X k)
  have halg : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range g)) A := by
    have : Algebra.IsIntegral S A := Algebra.IsIntegral.of_finite S A
    have hS_in : ∀ s : S, algebraMap S A s ∈ Algebra.adjoin F (Set.range g) := by
      intro s
      induction s using MvPolynomial.induction_on with
      | C a =>
        have ha : algebraMap S A (C a) = algebraMap F A a :=
          (IsScalarTower.algebraMap_apply F S A a).symm
        rw [ha]; exact Subalgebra.algebraMap_mem _ a
      | add s₁ s₂ hs₁ hs₂ => rw [map_add]; exact add_mem hs₁ hs₂
      | mul_X s₁ k hs₁ =>
        rw [map_mul]
        exact mul_mem hs₁ (Algebra.subset_adjoin ⟨k, rfl⟩)
    let φ : S →+* Algebra.adjoin F (Set.range g) :=
      { toFun := fun s => ⟨algebraMap S A s, hS_in s⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun s₁ s₂ => Subtype.ext (map_mul _ s₁ s₂)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun s₁ s₂ => Subtype.ext (map_add _ s₁ s₂) }
    refine ⟨fun x => ?_⟩
    obtain ⟨P, hP_monic, hPx⟩ := Algebra.IsIntegral.isIntegral (R := S) x
    refine ⟨P.map φ, (hP_monic.map φ).ne_zero, ?_⟩
    have hev : Polynomial.aeval x (P.map φ) = Polynomial.aeval x P := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
      rfl
    rw [hev, Polynomial.aeval_def, hPx]
  have hind : AlgebraicIndependent F g :=
    algebraicIndependent_of_le_trdeg_of_isAlgebraic g htr_ge halg
  have hcomp : MvPolynomial.aeval g = IsScalarTower.toAlgHom F S A := by
    apply MvPolynomial.algHom_ext
    intro k; simp [g]; rfl
  rw [AlgebraicIndependent, hcomp] at hind
  exact hind

lemma algebraMap_S'_injective {K : Type} [Field K] {n d c : ℕ} (hcd : c + d = n)
    (I₁ : Ideal (MvPolynomial (Fin n) K)) [I₁.IsPrime]
    (htr1 : Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ I₁) = (d : Cardinal))
    (hfin : Module.Finite (MvPolynomial (Fin d) (K' K n))
      (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁)) :
    Function.Injective
      (algebraMap (MvPolynomial (Fin d) (K' K n))
        (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁)) := by
  classical
  let R := MvPolynomial (Fin n) K
  let A := R ⧸ I₁
  let PVA := MvPolynomial (Fin n × Fin n) A
  let K₁V := FractionRing PVA
  have htr_ge : (d : Cardinal) ≤
      Algebra.trdeg (K' K n)
        (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁) := by
    obtain ⟨b, xb, hb⟩ := exists_isTranscendenceBasis' K A
    have hb_card : #b = (d : Cardinal) := hb.cardinalMk_eq_trdeg.trans htr1
    have hlift : ∀ x : b, ∃ r : R, Ideal.Quotient.mk I₁ r = xb x :=
      fun x => Ideal.Quotient.mk_surjective (xb x)
    let r_of : b → R := fun x => (hlift x).choose
    have hr_spec : ∀ x : b, Ideal.Quotient.mk I₁ (r_of x) = xb x :=
      fun x => (hlift x).choose_spec
    let y : b → MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁ :=
      fun x => Ideal.Quotient.mk (JIdeal hcd I₁) (PhiBy hcd (r_of x))
    have hy_ind : AlgebraicIndependent (K' K n) y := by
      rw [AlgebraicIndependent, injective_iff_map_eq_zero]
      intro P hP
      have hclear : ∀ u : MvPolynomial b (K' K n),
          ∃ (s : PV K n) (u₀ : MvPolynomial b (PV K n)), s ≠ 0 ∧
            MvPolynomial.map (algebraMap (PV K n) (K' K n)) u₀ =
              C (algebraMap (PV K n) (K' K n) s) * u := by
        intro u
        induction u using MvPolynomial.induction_on' with
        | monomial t c =>
          obtain ⟨⟨num, den⟩, hnd⟩ := IsLocalization.mk'_surjective (PV K n)⁰ c
          dsimp only at hnd
          refine ⟨den, monomial t num, mem_nonZeroDivisors_iff_ne_zero.mp den.2, ?_⟩
          rw [MvPolynomial.map_monomial, ← hnd, C_mul_monomial,
            IsLocalization.mk'_spec' (K' K n) num den]
        | add u₁ u₂ hu₁ hu₂ =>
          obtain ⟨s₁, p₁, hs₁, hp₁⟩ := hu₁
          obtain ⟨s₂, p₂, hs₂, hp₂⟩ := hu₂
          refine ⟨s₁ * s₂, C s₂ * p₁ + C s₁ * p₂, mul_ne_zero hs₁ hs₂, ?_⟩
          simp only [map_add, map_mul, map_C, hp₁, hp₂]; ring
      obtain ⟨s, P₀, hs0, hP₀⟩ := hclear P
      have hθ_eval : ∀ u₀ : MvPolynomial b (PV K n),
          thetaByRing hcd I₁ (MvPolynomial.aeval y
            (MvPolynomial.map (algebraMap (PV K n) (K' K n)) u₀)) =
            algebraMap PVA K₁V
              (MvPolynomial.map (MvPolynomial.aeval xb).toRingHom (mvSwap u₀)) := by
        intro u₀
        induction u₀ using MvPolynomial.induction_on with
        | C f =>
          rw [MvPolynomial.map_C, aeval_C, thetaByRing_algebraMap_K', baseChangeLiftK'_algebraMap,
            mvSwap_C, MvPolynomial.map_map]
          congr 1
          have hcomp : (MvPolynomial.aeval xb).toRingHom.comp (C : K →+* MvPolynomial b K) =
              algebraMap K A := RingHom.ext fun a => by simp
          rw [hcomp]
        | add u₁ u₂ hu₁ hu₂ =>
          rw [map_add, map_add, map_add, hu₁, hu₂, map_add, map_add, map_add]
        | mul_X u₁ x hu₁ =>
          rw [map_mul, MvPolynomial.map_X, map_mul, aeval_X, map_mul, hu₁,
            thetaByRing_mk_PhiBy hcd I₁ (r_of x), hr_spec x, map_mul, mvSwap_X]
          change _ * _ = algebraMap PVA K₁V
            (MvPolynomial.map (MvPolynomial.aeval xb).toRingHom (mvSwap u₁ * C (X x)))
          rw [map_mul, MvPolynomial.map_C, map_mul]
          change _ * _ = _ * algebraMap PVA K₁V (C (MvPolynomial.aeval xb (X x)))
          rw [aeval_X]
      have h0_K₁V : algebraMap PVA K₁V
          (MvPolynomial.map (MvPolynomial.aeval xb).toRingHom (mvSwap P₀)) = 0 := by
        rw [← hθ_eval P₀, hP₀, map_mul, hP, mul_zero, map_zero]
      have h0_PVA : MvPolynomial.map (MvPolynomial.aeval xb).toRingHom (mvSwap P₀) = 0 :=
        IsFractionRing.injective PVA K₁V (by rwa [map_zero])
      have hswap0 : mvSwap P₀ = 0 := by
        apply MvPolynomial.ext
        intro α
        rw [MvPolynomial.coeff_zero]
        apply hb.1
        rw [map_zero]
        have hc := congrArg (MvPolynomial.coeff α) h0_PVA
        rwa [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at hc
      have hP₀0 : P₀ = 0 := by
        rw [← mvSwap_left_inv P₀, hswap0, map_zero]
      rw [hP₀0, map_zero] at hP₀
      have hsK : algebraMap (PV K n) (K' K n) s ≠ 0 :=
        (map_ne_zero_iff (algebraMap (PV K n) (K' K n))
          (IsFractionRing.injective (PV K n) (K' K n))).mpr hs0
      have hCP : C (algebraMap (PV K n) (K' K n) s) ≠ (0 : MvPolynomial b (K' K n)) :=
        fun h => hsK (MvPolynomial.C_eq_zero.mp h)
      exact (mul_eq_zero.mp hP₀.symm).resolve_left hCP
    rw [← hb_card]
    exact hy_ind.cardinalMk_le_trdeg
  exact algebraMap_mvPoly_injective_of_trdeg_of_finite htr_ge hfin

lemma case2_isSeparable {K : Type} [Field K] {n d c : ℕ} (hcd : c + d = n)
    (I₁ : Ideal (MvPolynomial (Fin n) K)) [I₁.IsPrime]
    (hrank :
      c ≤ Module.finrank (FractionRing (MvPolynomial (Fin n) K ⧸ I₁))
        (Submodule.span (FractionRing (MvPolynomial (Fin n) K ⧸ I₁))
          { v : Fin n → FractionRing (MvPolynomial (Fin n) K ⧸ I₁) |
            ∃ g ∈ I₁, v = fun m =>
              algebraMap (MvPolynomial (Fin n) K ⧸ I₁)
                (FractionRing (MvPolynomial (Fin n) K ⧸ I₁))
                (Ideal.Quotient.mk I₁ (MvPolynomial.pderiv m g)) }))
    (hfin : Module.Finite (MvPolynomial (Fin d) (K' K n))
      (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁))
    [Algebra (FractionRing (MvPolynomial (Fin d) (K' K n)))
      (FractionRing (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁))]
    [IsScalarTower (MvPolynomial (Fin d) (K' K n))
      (FractionRing (MvPolynomial (Fin d) (K' K n)))
      (FractionRing (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁))]
    [IsScalarTower (MvPolynomial (Fin d) (K' K n))
      (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁)
      (FractionRing (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁))] :
    Algebra.IsSeparable (FractionRing (MvPolynomial (Fin d) (K' K n)))
      (FractionRing (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁)) := by
  classical
  have hc : c ≤ n := by omega
  let R := MvPolynomial (Fin n) K
  let S' := MvPolynomial (Fin d) (K' K n)
  let L' := FractionRing S'
  let A₁' := MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁
  let K₁' := FractionRing A₁'
  let A := R ⧸ I₁
  let K₁ := FractionRing A
  let PVA := MvPolynomial (Fin n × Fin n) A
  let K₁V := FractionRing PVA
  let ι₁ := @algebraMap A₁' K₁' (Ideal.Quotient.commRing (JIdeal hcd I₁)).toCommSemiring _ _
  have hfinLK : FiniteDimensional L' K₁' := finiteDimensional_fractionRing_of_finite hfin
  refine isSeparable_of_D_generators_eq_zero (JIdeal hcd I₁) hfinLK ?_
  obtain ⟨rows, τ, hrows_mem, hdet_K₁⟩ := exists_nonzero_minor_of_finrank_ge _ hrank
  let h : Fin c → R := fun i => (hrows_mem i).choose
  have hh_I₁ : ∀ i, h i ∈ I₁ := fun i => (hrows_mem i).choose_spec.1
  have hh_row : ∀ i m, rows i m =
      algebraMap A K₁ (Ideal.Quotient.mk I₁ (MvPolynomial.pderiv m (h i))) :=
    fun i m => congrFun (hrows_mem i).choose_spec.2 m
  let M : Matrix (Fin c) (Fin c) K₁' :=
    Matrix.of fun i j =>
      ι₁ (Ideal.Quotient.mk (JIdeal hcd I₁) (MvPolynomial.pderiv j (PhiBy hcd (h i))))
  let D := KaehlerDifferential.D L' K₁'
  let mk₁_alg : @AlgHom S' (MvPolynomial (Fin c) S') A₁' _ _
      (Ideal.Quotient.commRing (JIdeal hcd I₁)).toCommSemiring.toSemiring _ _ :=
    { toFun := Ideal.Quotient.mk (JIdeal hcd I₁)
      map_one' := map_one _
      map_mul' := map_mul _
      map_zero' := map_zero _
      map_add' := map_add _
      commutes' := fun _ => rfl }
  have hMD : ∀ i : Fin c,
      ∑ j : Fin c, M i j • D (ι₁ (Ideal.Quotient.mk (JIdeal hcd I₁) (X j))) = 0 := by
    intro i
    have hch := kaehlerD_chain_rule (A₁ := A₁') mk₁_alg (PhiBy hcd (h i))
    have h0 : Ideal.Quotient.mk (JIdeal hcd I₁) (PhiBy hcd (h i)) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_map_of_mem (PhiBy hcd).toRingHom (hh_I₁ i))
    change ∑ j : Fin c,
      ι₁ (mk₁_alg (MvPolynomial.pderiv j (PhiBy hcd (h i)))) • D (ι₁ (mk₁_alg (X j))) = 0
    rw [← hch]
    change D (ι₁ (Ideal.Quotient.mk (JIdeal hcd I₁) (PhiBy hcd (h i)))) = 0
    rw [h0, map_zero, map_zero]
  have hdet_smul : ∀ k : Fin c,
      M.det • D (ι₁ (Ideal.Quotient.mk (JIdeal hcd I₁) (X k))) = 0 :=
    det_smul_eq_zero_of_mul_smul_eq_zero M _ hMD
  have hM_det_ne : M.det ≠ 0 := by
    let P_mat : Matrix (Fin c) (Fin c) PVA :=
      Matrix.of fun i j =>
        ∑ m : Fin n, X (m, Fin.castLE hc j) * C (Ideal.Quotient.mk I₁ (MvPolynomial.pderiv m (h i)))
    have hΘ_entry : ∀ i j : Fin c, thetaFrac hcd I₁ (M i j) = algebraMap PVA K₁V (P_mat i j) := by
      intro i j
      rw [show M i j = ι₁ (Ideal.Quotient.mk (JIdeal hcd I₁)
            (MvPolynomial.pderiv j (PhiBy hcd (h i)))) from rfl, thetaFrac_algebraMap]
      have hp : MvPolynomial.pderiv j (PhiBy hcd (h i)) =
          eByEquiv (K' K n) hcd (linEquiv K n
            (∑ m : Fin n, C (genMat K n m (Fin.castLE hc j)) *
              MvPolynomial.map (algebraMap K (K' K n)) (MvPolynomial.pderiv m (h i)))) := by
        change MvPolynomial.pderiv j (eByEquiv (K' K n) hcd
          (linEquiv K n (MvPolynomial.map (algebraMap K (K' K n)) (h i)))) = _
        rw [pderiv_eByEquiv, pderiv_linEquiv]
        congr 1
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_mul, ← MvPolynomial.algebraMap_eq, (linEquiv K n).commutes,
          MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_map]
      rw [hp]
      change baseChangeEval I₁ ((linEquiv K n).symm ((eByEquiv (K' K n) hcd).symm
        (eByEquiv (K' K n) hcd (linEquiv K n _)))) = _
      simp only [AlgEquiv.symm_apply_apply]
      change baseChangeEval I₁ (∑ m : Fin n, _) = algebraMap PVA K₁V (∑ m : Fin n, _)
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, baseChangeEval_C_genMat, baseChangeEval_map_algebraMap, map_mul]
    have hΘ_det : thetaFrac hcd I₁ M.det = algebraMap PVA K₁V P_mat.det := by
      rw [RingHom.map_det (thetaFrac hcd I₁) M, RingHom.map_det (algebraMap PVA K₁V) P_mat]
      congr 1; refine Matrix.ext fun i j => hΘ_entry i j
    let spec : PVA →+* K₁ :=
      MvPolynomial.eval₂Hom (algebraMap A K₁)
        fun p : Fin n × Fin n =>
          if ∃ j : Fin c, p.2 = Fin.castLE hc j ∧ p.1 = τ j then (1 : K₁) else 0
    have hspec_det : spec P_mat.det = (Matrix.of fun i j : Fin c => rows i (τ j)).det := by
      rw [RingHom.map_det spec P_mat]
      congr 1
      refine Matrix.ext fun i j => ?_
      change spec (∑ m : Fin n, X (m, Fin.castLE hc j) *
        C (Ideal.Quotient.mk I₁ (MvPolynomial.pderiv m (h i)))) = rows i (τ j)
      rw [map_sum, Finset.sum_eq_single (τ j)]
      · rw [map_mul]
        change MvPolynomial.eval₂ (algebraMap A K₁) _ (X (τ j, Fin.castLE hc j)) *
          MvPolynomial.eval₂ (algebraMap A K₁) _
            (C (Ideal.Quotient.mk I₁ (MvPolynomial.pderiv (τ j) (h i)))) = rows i (τ j)
        rw [MvPolynomial.eval₂_X, MvPolynomial.eval₂_C, if_pos ⟨j, rfl, rfl⟩, one_mul, hh_row]
      · intro m _ hm
        rw [map_mul]
        change MvPolynomial.eval₂ (algebraMap A K₁) _ (X (m, Fin.castLE hc j)) *
          MvPolynomial.eval₂ (algebraMap A K₁) _
            (C (Ideal.Quotient.mk I₁ (MvPolynomial.pderiv m (h i)))) = 0
        rw [MvPolynomial.eval₂_X, MvPolynomial.eval₂_C, if_neg, zero_mul]
        rintro ⟨j', hj', hm'⟩
        have hjj : j = j' := Fin.castLE_injective hc hj'
        exact hm (hm'.trans (congrArg τ hjj.symm))
      · intro hnot; exact absurd (Finset.mem_univ (τ j)) hnot
    intro h0
    rw [h0, map_zero] at hΘ_det
    have hP0 : P_mat.det = 0 :=
      IsFractionRing.injective PVA K₁V (hΘ_det.symm.trans (map_zero _).symm)
    rw [hP0, map_zero] at hspec_det
    exact hdet_K₁ hspec_det.symm
  intro j
  have h := hdet_smul j
  have := congrArg (fun v => M.det⁻¹ • v) h
  simpa [smul_smul, inv_mul_cancel₀ hM_det_ne] using this

end OMA.P_mo_211153

theorem OMA.solution : type_of% @OMA.S_mo_211153.main := by
  classical
  intro K _ n d I₁ I₂ _ _ hne hd1 hd2 F hF
  open OMA.P_mo_211153 in
  let R := MvPolynomial (Fin n) K
  obtain ⟨hdn, htr1⟩ := trdeg_eq_of_ringKrullDim_eq I₁ hd1
  have hnotle : ¬ (I₁ ≤ I₂) := not_le_of_prime_ne_same_dim I₁ I₂ hne hd1 hd2
  let c := n - d
  have hcd : c + d = n := Nat.sub_add_cancel hdn
  have hc : c ≤ n := Nat.sub_le n d
  rw [OMA.S_mo_211153.jacobianIdeal, sup_le_iff]
  refine ⟨?_, ?_⟩
  · rw [hF]; exact inf_le_left.trans le_sup_left
  · rw [Ideal.span_le]
    rintro p ⟨f, σ, hf_F, rfl⟩
    have hf : ∀ i : Fin c, f i ∈ I₁ ⊓ I₂ := fun i => hF ▸ Ideal.subset_span (hf_F i)
    let A := R ⧸ I₁
    let K₁ := FractionRing A
    let W := Submodule.span K₁
      { v : Fin n → K₁ | ∃ g ∈ I₁, v = fun m =>
          algebraMap A K₁ (Ideal.Quotient.mk I₁ (MvPolynomial.pderiv m g)) }
    by_cases hrank : Module.finrank K₁ W < c
    · exact Ideal.mem_sup_left (case1_small_gradient_rank I₁ hrank f (fun i => (hf i).1) σ)
    · push Not at hrank
      let R' := MvPolynomial (Fin n) (K' K n)
      let S' := MvPolynomial (Fin d) (K' K n)
      let mapR : R →ₐ[K] R' := MvPolynomial.mapAlgHom (Algebra.ofId K (K' K n))
      let Φ : R →ₐ[K] R' := ((linEquiv K n).toAlgHom.restrictScalars K).comp mapR
      have hJ_notle : ¬ (JIdeal hcd I₁ ≤ JIdeal hcd I₂) := by
        intro hle
        apply hnotle
        intro p hp1
        have hpJ₂ : PhiBy hcd p ∈ JIdeal hcd I₂ :=
          hle (Ideal.mem_map_of_mem (PhiBy hcd).toRingHom hp1)
        have h0 : thetaByRing hcd I₂ (Ideal.Quotient.mk (JIdeal hcd I₂) (PhiBy hcd p)) = 0 := by
          rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hpJ₂, map_zero]
        rw [thetaByRing_mk_PhiBy hcd I₂ p] at h0
        have hC0 : (C (Ideal.Quotient.mk I₂ p) : MvPolynomial (Fin n × Fin n) (R ⧸ I₂)) = 0 :=
          IsFractionRing.injective _ _ (h0.trans (map_zero _).symm)
        exact (Ideal.Quotient.eq_zero_iff_mem).mp (MvPolynomial.C_eq_zero.mp hC0)
      have hfin : Module.Finite S'
          (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁) :=
        module_finite_By_quot_J₁ hcd I₁ htr1
      have hinjS : Function.Injective (algebraMap S'
          (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁)) :=
        algebraMap_S'_injective hcd I₁ htr1 hfin
      let ι₁ := @algebraMap
        (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁)
        (FractionRing (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁))
        (Ideal.Quotient.commRing (JIdeal hcd I₁)).toCommSemiring _ _
      have hS_K₁'_inj : Function.Injective (ι₁.comp (algebraMap S' _)) :=
        fun a b hab => hinjS
          (IsFractionRing.injective
            (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁)
            (FractionRing
              (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁))
            hab)
      let : Algebra (FractionRing S')
          (FractionRing (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁)) :=
        (IsFractionRing.lift hS_K₁'_inj).toAlgebra
      have : IsScalarTower S' (FractionRing S')
          (FractionRing (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁)) :=
        IsScalarTower.of_algebraMap_eq fun s =>
          (IsFractionRing.lift_algebraMap hS_K₁'_inj s).symm
      have hsep : Algebra.IsSeparable (FractionRing S')
          (FractionRing (MvPolynomial (Fin c) (MvPolynomial (Fin d) (K' K n)) ⧸ JIdeal hcd I₁)) :=
        case2_isSeparable hcd I₁ hrank hfin
      have hF_J : ∀ i : Fin c, PhiBy hcd (f i) ∈ JIdeal hcd I₁ ⊓ JIdeal hcd I₂ := fun i =>
        ⟨Ideal.mem_map_of_mem (PhiBy hcd).toRingHom (hf i).1,
          Ideal.mem_map_of_mem (PhiBy hcd).toRingHom (hf i).2⟩
      have hDy_By :
          Matrix.det (Matrix.of fun i j : Fin c => MvPolynomial.pderiv j (PhiBy hcd (f i))) ∈
            JIdeal hcd I₁ ⊔ JIdeal hcd I₂ :=
        kahler_bezoutian_mem_sup (JIdeal hcd I₁) (JIdeal hcd I₂) hJ_notle hfin hinjS
          (fun i => PhiBy hcd (f i)) hF_J
      have hDy_R' :
          Matrix.det (Matrix.of fun i j : Fin c =>
            MvPolynomial.pderiv (Fin.castLE hc j) (linEquiv K n (mapR (f i)))) ∈
            Ideal.map Φ.toRingHom (I₁ ⊔ I₂) := by
        have hdet_eq :
            (eByEquiv (K' K n) hcd).symm
              (Matrix.det (Matrix.of fun i j : Fin c => MvPolynomial.pderiv j (PhiBy hcd (f i)))) =
            Matrix.det (Matrix.of fun i j : Fin c =>
              MvPolynomial.pderiv (Fin.castLE hc j) (linEquiv K n (mapR (f i)))) := by
          change (eByEquiv (K' K n) hcd).symm.toRingHom _ = _
          rw [RingHom.map_det]
          congr 1
          refine Matrix.ext fun i j => ?_
          change (eByEquiv (K' K n) hcd).symm
            (MvPolynomial.pderiv j (eByEquiv (K' K n) hcd (linEquiv K n (mapR (f i))))) = _
          rw [pderiv_eByEquiv, AlgEquiv.symm_apply_apply]
          rfl
        rw [← hdet_eq]
        have hsup : Ideal.map (eByEquiv (K' K n) hcd).symm.toRingHom
            (JIdeal hcd I₁ ⊔ JIdeal hcd I₂) = Ideal.map Φ.toRingHom (I₁ ⊔ I₂) := by
          rw [Ideal.map_sup, Ideal.map_sup, JIdeal, JIdeal, Ideal.map_map, Ideal.map_map]
          congr 1 <;> (congr 1; apply RingHom.ext; intro q; simp [PhiBy, Φ, mapR])
        rw [← hsup]
        exact Ideal.mem_map_of_mem _ hDy_By
      exact extract_all_minors hdn I₁ I₂ f hDy_R' σ

import OMAStatements.S_mo_350814

open OMA.S_mo_350814 MvPolynomial
open scoped BigOperators

namespace OMA.P_mo_350814

lemma map_mono (K : Type) [Field K] {n d : ℕ} (A : Fin n → Fin d → ℤ)
    (u : Fin n →₀ ℕ) (r : K) :
    toricMap K A (monomial u r) = AddMonoidAlgebra.single (degA A u) r := by
  rw [toricMap, aeval_monomial]
  simp only [AddMonoidAlgebra.single_pow, one_pow, Finsupp.prod, AddMonoidAlgebra.prod_single,
    Finset.prod_const_one, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  have he : (∑ i ∈ u.support, u i • A i) = degA A u := by
    ext j
    simp [degA, Finsupp.sum, Finset.sum_apply, nsmul_eq_mul]
  rw [he]

lemma bin_mem (K : Type) [Field K] {n d : ℕ} (A : Fin n → Fin d → ℤ)
    (u v : Fin n →₀ ℕ) :
    monicBinomial (K := K) u v ∈ toricIdeal K A ↔ degA A u = degA A v := by
  change toricMap K A (monomial u 1 - monomial v 1) = 0 ↔ _
  rw [map_sub, sub_eq_zero, map_mono, map_mono, AddMonoidAlgebra.single_left_inj one_ne_zero]

lemma kernel_le (K : Type) [Field K] {n d : ℕ} (A : Fin n → Fin d → ℤ)
    (J : Ideal (MvPolynomial (Fin n) K))
    (hJ : ∀ u v, degA A u = degA A v → monicBinomial (K := K) u v ∈ J) :
    toricIdeal K A ≤ J := by
  classical
  let rep (a : Fin d → ℤ) : Fin n →₀ ℕ := if h : ∃ u, degA A u = a then h.choose else 0
  have hrep (u : Fin n →₀ ℕ) : degA A (rep (degA A u)) = degA A u := by
    dsimp [rep]
    rw [dif_pos ⟨u, rfl⟩]
    exact Exists.choose_spec (show ∃ x, degA A x = degA A u from ⟨u, rfl⟩)
  let q := Ideal.Quotient.mk J
  let L : AddMonoidAlgebra K (Fin d → ℤ) →+ _ :=
    (Finsupp.liftAddHom fun a => q.toAddMonoidHom.comp (monomial (rep a)).toAddMonoidHom).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have h (p : MvPolynomial (Fin n) K) : L (toricMap K A p) = q p := by
    induction p using MvPolynomial.induction_on' with
    | monomial u r =>
      rw [map_mono]
      change Finsupp.liftAddHom _ (Finsupp.single (degA A u) r) = _
      rw [Finsupp.liftAddHom_apply_single]
      change q (monomial (rep (degA A u)) r) = q (monomial u r)
      have hq : q (monomial (rep (degA A u)) 1) = q (monomial u 1) :=
        (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (hJ _ _ (hrep u))
      simpa only [← map_mul, C_mul_monomial, mul_one] using congrArg (fun x => q (C r) * x) hq
    | add p q' hp hq =>
      rw [map_add, map_add, map_add, hp, hq]
  intro p hp
  change toricMap K A p = 0 at hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← h p, hp, map_zero]

lemma deg_add {n d : ℕ} (A : Fin n → Fin d → ℤ) (u v : Fin n →₀ ℕ) :
    degA A (u + v) = degA A u + degA A v := by
  ext j
  simp only [degA, Pi.add_apply]
  rw [Finsupp.sum_add_index']
  · intro i; simp
  · intro i a b; simp [add_mul]

lemma mono_mul {K : Type} [CommRing K] {n : ℕ} (u v : Fin n →₀ ℕ) :
    monomial u (1 : K) * monomial v 1 = monomial (u + v) 1 := by simp [monomial_mul]

lemma disj_sup {n : ℕ} (u v : Fin n →₀ ℕ) (h : Disjoint u.support v.support) :
    u ⊔ v = u + v := by
  ext i
  have hh : u i = 0 ∨ v i = 0 := by
    by_contra! h'
    exact Finset.disjoint_left.mp h (Finsupp.mem_support_iff.mpr h'.1)
      (Finsupp.mem_support_iff.mpr h'.2)
  rcases hh with hu | hv
  · simp [Finsupp.sup_apply, hu]
  · simp [Finsupp.sup_apply, hv]

noncomputable def cubicJ (K : Type) [Field K] : Ideal (MvPolynomial (Fin 4) K) :=
  Ideal.span ({X (0 : Fin 4) * X 2 - X 1 ^ 2,
          X 0 * X 3 - X 1 * X 2,
          X 1 * X 3 - X 2 ^ 2} : Set (MvPolynomial (Fin 4) K))

noncomputable def vec (a b c d : ℕ) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a,b,c,d]

lemma vec_eta (u : Fin 4 →₀ ℕ) : vec (u 0) (u 1) (u 2) (u 3) = u := by
  ext i
  fin_cases i <;> simp [vec]

lemma cubic_deg (a b c d : ℕ) :
    degA twistedCubicMatrix (vec a b c d) =
      ![3*(a:ℤ)+2*b+c, (b:ℤ)+2*c+3*d] := by
  ext j
  fin_cases j <;> simp [degA, Finsupp.sum_fintype, Fin.sum_univ_succ, vec, twistedCubicMatrix] <;> ring

lemma cubic_mono (K : Type) [Field K] (a b c d : ℕ) :
    monomial (vec a b c d) (1 : K) =
      X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Fin.prod_univ_succ, vec]
  ring

lemma cubic_rel (K : Type) [Field K] :
    let q := Ideal.Quotient.mk (cubicJ K)
    q (X 0 * X 2) = q (X 1 ^ 2) ∧ q (X 0 * X 3) = q (X 1 * X 2) ∧
      q (X 1 * X 3) = q (X 2 ^ 2) := by
  dsimp
  repeat' constructor
  all_goals
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2
    apply Ideal.subset_span
    simp

lemma normalize (K : Type) [Field K] (a b c d : ℕ) :
    ∃ a' b' c' d' : ℕ,
      (a' = 0 ∨ c' = 0) ∧ (a' = 0 ∨ d' = 0) ∧ (b' = 0 ∨ d' = 0) ∧
      3*a+2*b+c = 3*a'+2*b'+c' ∧ b+2*c+3*d = b'+2*c'+3*d' ∧
      Ideal.Quotient.mk (cubicJ K) (monomial (vec a b c d) 1) =
        Ideal.Quotient.mk (cubicJ K) (monomial (vec a' b' c' d') 1) := by
  generalize hm : a+d = m
  induction m using Nat.strong_induction_on generalizing a b c d with
  | h m ih =>
    have ⟨h02,h03,h13⟩ := cubic_rel K
    simp only [map_mul, map_pow] at h02 h03 h13
    by_cases hac : 0 < a ∧ 0 < c
    · obtain ⟨a',b',c',d',hn1,hn2,hn3,he1,he2,hq⟩ :=
        ih (a-1+d) (by omega) (a-1) (b+2) (c-1) d rfl
      refine ⟨a',b',c',d',hn1,hn2,hn3,by omega,by omega,?_⟩
      rw [← hq]
      simp only [cubic_mono, map_mul, map_pow]
      have ha : a = a-1+1 := by omega
      have hc : c = c-1+1 := by omega
      conv_lhs => rw [ha, hc]
      simp only [pow_add, pow_one]
      linear_combination (Ideal.Quotient.mk (cubicJ K) (X 0) ^ (a-1) * Ideal.Quotient.mk (cubicJ K) (X 1) ^ b * Ideal.Quotient.mk (cubicJ K) (X 2) ^ (c-1) * Ideal.Quotient.mk (cubicJ K) (X 3) ^ d) * h02
    · by_cases had : 0 < a ∧ 0 < d
      · obtain ⟨a',b',c',d',hn1,hn2,hn3,he1,he2,hq⟩ :=
          ih (a-1+(d-1)) (by omega) (a-1) (b+1) (c+1) (d-1) rfl
        refine ⟨a',b',c',d',hn1,hn2,hn3,by omega,by omega,?_⟩
        rw [← hq]
        simp only [cubic_mono, map_mul, map_pow]
        have ha : a = a-1+1 := by omega
        have hd : d = d-1+1 := by omega
        conv_lhs => rw [ha, hd]
        simp only [pow_add, pow_one]
        linear_combination (Ideal.Quotient.mk (cubicJ K) (X 0) ^ (a-1) * Ideal.Quotient.mk (cubicJ K) (X 1) ^ b * Ideal.Quotient.mk (cubicJ K) (X 2) ^ c * Ideal.Quotient.mk (cubicJ K) (X 3) ^ (d-1)) * h03
      · by_cases hbd : 0 < b ∧ 0 < d
        · obtain ⟨a',b',c',d',hn1,hn2,hn3,he1,he2,hq⟩ :=
            ih (a+(d-1)) (by omega) a (b-1) (c+2) (d-1) rfl
          refine ⟨a',b',c',d',hn1,hn2,hn3,by omega,by omega,?_⟩
          rw [← hq]
          simp only [cubic_mono, map_mul, map_pow]
          have hb : b = b-1+1 := by omega
          have hd : d = d-1+1 := by omega
          conv_lhs => rw [hb, hd]
          simp only [pow_add, pow_one]
          linear_combination (Ideal.Quotient.mk (cubicJ K) (X 0) ^ a * Ideal.Quotient.mk (cubicJ K) (X 1) ^ (b-1) * Ideal.Quotient.mk (cubicJ K) (X 2) ^ c * Ideal.Quotient.mk (cubicJ K) (X 3) ^ (d-1)) * h13
        · exact ⟨a,b,c,d,by omega,by omega,by omega,rfl,rfl,rfl⟩

lemma cubic_bin (K : Type) [Field K] (u v : Fin 4 →₀ ℕ)
    (h : degA twistedCubicMatrix u = degA twistedCubicMatrix v) :
    monicBinomial (K := K) u v ∈ cubicJ K := by
  rw [← vec_eta u, ← vec_eta v] at h ⊢
  rw [cubic_deg, cubic_deg] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  obtain ⟨a,b,c,d,ha,hb,hc,he1,he2,hq⟩ := normalize K (u 0) (u 1) (u 2) (u 3)
  obtain ⟨e,f,g,i,hd,he,hf,hf1,hf2,hr⟩ := normalize K (v 0) (v 1) (v 2) (v 3)
  have hh : a = e ∧ b = f ∧ c = g ∧ d = i := by omega
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hh
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 (hq.trans hr.symm)

end OMA.P_mo_350814

open OMA.P_mo_350814

theorem OMA.solution : type_of% @OMA.S_mo_350814.main := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro K _ n d A
    refine ⟨bin_mem K A, le_antisymm (kernel_le K A _ ?_) (Ideal.span_le.mpr ?_), ?_⟩
    · intro u v h
      exact Ideal.subset_span ⟨u,v,h,rfl⟩
    · rintro _ ⟨u,v,h,rfl⟩
      exact (bin_mem K A u v).2 h
    · exact RingHom.ker_isPrime _
  · intro K _ n d A u₁ v₁ u₂ v₂
    refine ⟨?_,?_⟩
    · simp only [spolyBinomial, monicBinomial, mul_sub, mono_mul,
        tsub_add_cancel_of_le le_sup_left, tsub_add_cancel_of_le le_sup_right]
      ring
    · intro w z u v h
      refine ⟨?_,?_⟩
      · simp only [monicBinomial, mul_sub, mono_mul, tsub_add_cancel_of_le h]
        ring
      · intro hv
        rw [deg_add, ← hv, ← deg_add, tsub_add_cancel_of_le h]
  · intro K _ n u₁ v₁ u₂ v₂ h
    simp only [spolyBinomial, monicBinomial, disj_sup _ _ h, add_tsub_cancel_left,
      add_tsub_cancel_right, mul_sub, mono_mul]
    simp only [add_comm u₂ u₁, add_comm u₂ v₁, add_comm u₁ v₂, add_comm v₂ v₁]
    ring
  · intro K _
    change toricIdeal K twistedCubicMatrix = cubicJ K
    apply le_antisymm (kernel_le K _ _ (cubic_bin K))
    apply Ideal.span_le.mpr
    intro p hp
    simp [cubicJ] at hp
    rcases hp with rfl | rfl | rfl
    · convert (bin_mem K twistedCubicMatrix (vec 1 0 1 0) (vec 0 2 0 0)).2 (by rw [cubic_deg, cubic_deg]; decide) using 1 <;> simp [monicBinomial,cubic_mono]
    · convert (bin_mem K twistedCubicMatrix (vec 1 0 0 1) (vec 0 1 1 0)).2 (by rw [cubic_deg, cubic_deg]; decide) using 1 <;> simp [monicBinomial,cubic_mono]
    · convert (bin_mem K twistedCubicMatrix (vec 0 1 0 1) (vec 0 0 2 0)).2 (by rw [cubic_deg, cubic_deg]; decide) using 1 <;> simp [monicBinomial,cubic_mono]

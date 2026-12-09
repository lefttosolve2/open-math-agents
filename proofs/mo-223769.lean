import OMAStatements.S_mo_223769


open Polynomial CommRing

/-- subalgebra of polynomials with vanishing linear coefficient: the cusp ring `Q[T^2,T^3]` -/
def Rs : Subalgebra ℚ (Polynomial ℚ) where
  carrier := {p | p.coeff 1 = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [Polynomial.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, ha, hb]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    simp [ha, hb]
  algebraMap_mem' := by
    intro r
    simp

lemma mem_Rs {p : Polynomial ℚ} : p ∈ Rs ↔ p.coeff 1 = 0 := Iff.rfl

/-- the submodule `{f | f'(0) = a f(0)}` of `Q[T]` over the cusp ring -/
def Ip (a : ℚ) : Submodule Rs (Polynomial ℚ) where
  carrier := {f | f.coeff 1 = a * f.coeff 0}
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq] at *
    simp [hf, hg, mul_add]
  zero_mem' := by simp
  smul_mem' := by
    intro r f hf
    simp only [Set.mem_ofPred_eq] at *
    have hr : r.1.coeff 1 = 0 := r.2
    rw [Subalgebra.smul_def, smul_eq_mul]
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, hf, hr]
    ring

lemma mem_Ip {a : ℚ} {f : Polynomial ℚ} : f ∈ Ip a ↔ f.coeff 1 = a * f.coeff 0 := Iff.rfl

lemma Xpow_mem_Ip (a : ℚ) {k : ℕ} (hk : 2 ≤ k) : (X : Polynomial ℚ) ^ k ∈ Ip a := by
  rw [mem_Ip]
  have h1 : k ≠ 1 := by omega
  have h0 : k ≠ 0 := by omega
  simp [Polynomial.coeff_X_pow, Ne.symm h1, Ne.symm h0]

lemma Ip_mul_Ip : Ip 1 * Ip (-1) = (1 : Submodule Rs (Polynomial ℚ)) := by
  apply le_antisymm
  · rw [Submodule.mul_le]
    intro m hm n hn
    rw [mem_Ip] at hm hn
    rw [Submodule.mem_one]
    refine ⟨⟨m * n, ?_⟩, rfl⟩
    rw [mem_Rs, Polynomial.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, hm, hn]
  · intro p hp
    rw [Submodule.mem_one] at hp
    obtain ⟨r, rfl⟩ := hp
    set S := Ip 1 * Ip (-1) with hS
    have hmul : ∀ m n : Polynomial ℚ, m ∈ Ip 1 → n ∈ Ip (-1) → m * n ∈ S :=
      fun m n hm hn => Submodule.mul_mem_mul hm hn
    have e1 : (1 + X : Polynomial ℚ) ∈ Ip 1 := by rw [mem_Ip]; simp [Polynomial.coeff_one]
    have e2 : (1 - X : Polynomial ℚ) ∈ Ip (-1) := by rw [mem_Ip]; simp [Polynomial.coeff_one]
    have hX4 : ∀ m, 4 ≤ m → (X : Polynomial ℚ) ^ m ∈ S := by
      intro m hm
      have := hmul (X ^ 2) (X ^ (m - 2)) (Xpow_mem_Ip 1 le_rfl) (Xpow_mem_Ip (-1) (by omega))
      rwa [← pow_add, show 2 + (m - 2) = m by omega] at this
    have h3 : (X : Polynomial ℚ) ^ 3 ∈ S := by
      have a1 := hmul (X ^ 3) (1 - X) (Xpow_mem_Ip 1 (by norm_num)) e2
      have a2 := hX4 4 le_rfl
      have : (X : Polynomial ℚ) ^ 3 = X ^ 3 * (1 - X) + X ^ 4 := by ring
      rw [this]
      exact S.add_mem a1 a2
    have h2 : (X : Polynomial ℚ) ^ 2 ∈ S := by
      have a1 := hmul (X ^ 2) (1 - X) (Xpow_mem_Ip 1 le_rfl) e2
      have : (X : Polynomial ℚ) ^ 2 = X ^ 2 * (1 - X) + X ^ 3 := by ring
      rw [this]
      exact S.add_mem a1 h3
    have h1 : (1 : Polynomial ℚ) ∈ S := by
      have a1 := hmul (1 + X) (1 - X) e1 e2
      have : (1 : Polynomial ℚ) = (1 + X) * (1 - X) + X ^ 2 := by ring
      rw [this]
      exact S.add_mem a1 h2
    have hk : ∀ k : ℕ, k ≠ 1 → (X : Polynomial ℚ) ^ k ∈ S := by
      intro k hk1
      rcases Nat.lt_or_ge k 2 with h | h
      · have : k = 0 := by omega
        subst this; simpa using h1
      · rcases Nat.lt_or_ge k 4 with h' | h'
        · have : k = 2 ∨ k = 3 := by omega
          rcases this with rfl | rfl
          · exact h2
          · exact h3
        · exact hX4 k h'
    have hr := r.2
    rw [mem_Rs] at hr
    have hsum : (algebraMap Rs (Polynomial ℚ) r) = ∑ i ∈ Finset.range (r.1.natDegree + 1),
        C (r.1.coeff i) * X ^ i := by
      exact (Polynomial.as_sum_range_C_mul_X_pow r.1)
    rw [hsum]
    refine S.sum_mem fun i _ => ?_
    by_cases hi : i = 1
    · subst hi; simp [hr]
    · have hC : C (r.1.coeff i) ∈ Rs := by rw [mem_Rs]; simp
      have := S.smul_mem (⟨C (r.1.coeff i), hC⟩ : Rs) (hk i hi)
      simpa [Subalgebra.smul_def] using this

/-- the invertible fractional ideal giving a non-trivial line bundle on the cusp -/
def Iu : (Submodule Rs (Polynomial ℚ))ˣ :=
  ⟨Ip 1, Ip (-1), Ip_mul_Ip, by rw [mul_comm]; exact Ip_mul_Ip⟩

lemma Pic_Rs_ne : Submodule.unitsToPic Rs (Polynomial ℚ) Iu ≠ 1 := by
  intro h
  have h' : Iu ∈ (Submodule.unitsToPic Rs (Polynomial ℚ)).ker := h
  rw [Submodule.ker_unitsToPic] at h'
  obtain ⟨u, hu⟩ := h'
  have hu' : (Submodule.span Rs {(u : Polynomial ℚ)}) = Ip 1 := by
    have := congrArg (fun w : (Submodule Rs (Polynomial ℚ))ˣ => (w : Submodule Rs (Polynomial ℚ))) hu
    simpa [Iu] using this
  have hmem : (1 + X : Polynomial ℚ) ∈ Ip 1 := by rw [mem_Ip]; simp [Polynomial.coeff_one]
  rw [← hu', Submodule.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [Subalgebra.smul_def, smul_eq_mul] at hr
  rw [← hc] at hr
  have h1 := congrArg (fun p => p.coeff 1) hr
  simp only [Polynomial.coeff_mul_C] at h1
  have : r.1.coeff 1 = 0 := r.2
  simp [this, Polynomial.coeff_one] at h1

open OMA.S_mo_223769

/-- the map `Q[x][y] -> Q[T]`, `x -> T^2`, `y -> T^3` -/
noncomputable def psi0 : B →+* Polynomial ℚ :=
  Polynomial.eval₂RingHom (expand ℚ 2).toRingHom ((X : Polynomial ℚ) ^ 3)

lemma psi0_C (a : Polynomial ℚ) : psi0 (C a) = expand ℚ 2 a := by
  simp [psi0]

lemma psi0_X : psi0 (X : B) = (X : Polynomial ℚ) ^ 3 := by
  simp [psi0]

lemma psi0_mem (b : B) : psi0 b ∈ Rs := by
  induction b using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact Rs.add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, psi0_C, psi0_X]
    refine Rs.mul_mem ?_ (Rs.pow_mem ?_ n)
    · rw [mem_Rs, coeff_expand (by norm_num)]
      simp
    · rw [mem_Rs]; simp [Polynomial.coeff_X_pow]

noncomputable def psi : B →+* Rs := psi0.codRestrict Rs psi0_mem

lemma psi_coe (b : B) : (psi b).1 = psi0 b := rfl

lemma psi0_tt : psi0 tt = 0 := by
  simp only [tt, map_sub, map_pow, psi0_X, psi0_C]
  rw [sub_eq_zero]
  simp [expand_X, ← pow_mul]

lemma psi_tt : psi tt = 0 := Subtype.ext (by simpa [psi_coe] using psi0_tt)

noncomputable def e0 : Fib →+* Rs :=
  Ideal.Quotient.lift (Ideal.span {tt}) psi (by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨q, rfl⟩ := ha
    rw [map_mul, psi_tt, zero_mul])

lemma e0_mk (b : B) : e0 (Ideal.Quotient.mk (Ideal.span {tt}) b) = psi b := by
  simp [e0]

lemma e0_surj : Function.Surjective e0 := by
  intro q
  have hq := q.2
  rw [mem_Rs] at hq
  have key : ∀ s : Finset ℕ, (∀ i ∈ s, i ≠ 1) →
      ∃ b : B, psi0 b = ∑ i ∈ s, C (q.1.coeff i) * (X : Polynomial ℚ) ^ i := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | insert a s ha ih =>
      intro hs
      obtain ⟨b, hb⟩ := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
      have hne : a ≠ 1 := hs a (Finset.mem_insert_self _ _)
      rw [Finset.sum_insert ha]
      obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' a
      · refine ⟨C (C (q.1.coeff a) * X ^ k) + b, ?_⟩
        rw [map_add, hb, psi0_C]
        congr 1
        simp [hk, ← pow_mul]
      · have hk3 : 3 ≤ a := by omega
        refine ⟨C (C (q.1.coeff a) * X ^ (k - 1)) * X + b, ?_⟩
        rw [map_add, hb, map_mul, psi0_C, psi0_X]
        congr 1
        simp only [map_mul, expand_X, map_pow, expand_C, ← pow_mul]
        rw [mul_assoc, ← pow_add]
        congr 2
        omega
  obtain ⟨b, hb⟩ := key ((Finset.range (q.1.natDegree + 1)).erase 1)
    (fun i hi => (Finset.mem_erase.mp hi).1)
  refine ⟨Ideal.Quotient.mk (Ideal.span {tt}) b, ?_⟩
  rw [e0_mk]
  apply Subtype.ext
  rw [psi_coe, hb]
  have h1 := Polynomial.as_sum_range_C_mul_X_pow q.1
  conv_rhs => rw [h1]
  by_cases hmem : 1 ∈ Finset.range (q.1.natDegree + 1)
  · rw [← Finset.sum_erase_add _ _ hmem]
    simp [hq]
  · rw [Finset.erase_eq_of_notMem hmem]

lemma e0_inj : Function.Injective e0 := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [e0_mk] at hx
  have hb0 : psi0 b = 0 := by
    have := congrArg Subtype.val hx
    simpa [psi_coe] using this
  have hm : tt.Monic := monic_X_pow_sub_C _ (by norm_num)
  have hdeg : (b %ₘ tt).natDegree ≤ 1 := by
    have h1 := natDegree_modByMonic_lt b hm (by
      intro h
      have := congrArg natDegree h
      rw [natDegree_X_pow_sub_C] at this
      simp at this)
    rw [natDegree_X_pow_sub_C] at h1
    omega
  have hr := eq_X_add_C_of_natDegree_le_one hdeg
  set c1 := (b %ₘ tt).coeff 1 with hc1
  set c0 := (b %ₘ tt).coeff 0 with hc0
  have hdec : b %ₘ tt + tt * (b /ₘ tt) = b := modByMonic_add_div b tt
  have hrz : psi0 (b %ₘ tt) = 0 := by
    have := congrArg psi0 hdec
    rw [map_add, map_mul, psi0_tt, zero_mul, add_zero, hb0] at this
    exact this
  rw [hr, map_add, map_mul, psi0_C, psi0_X, psi0_C] at hrz
  have hk0 : ∀ k, c0.coeff k = 0 := by
    intro k
    have := congrArg (fun p => p.coeff (2 * k)) hrz
    simp only [coeff_add, coeff_mul_X_pow', coeff_expand (by norm_num : 0 < 2), coeff_zero] at this
    have e1 : 2 * k / 2 = k := by omega
    split_ifs at this <;> first | omega | simpa [e1] using this
  have hk1 : ∀ k, c1.coeff k = 0 := by
    intro k
    have := congrArg (fun p => p.coeff (2 * k + 3)) hrz
    simp only [coeff_add, coeff_mul_X_pow', coeff_expand (by norm_num : 0 < 2), coeff_zero] at this
    have e1 : (2 * k + 3 - 3) / 2 = k := by omega
    split_ifs at this <;> first | omega | simpa [e1] using this
  have h0 : c0 = 0 := Polynomial.ext (fun k => by simpa using hk0 k)
  have h1 : c1 = 0 := Polynomial.ext (fun k => by simpa using hk1 k)
  have hrr : b %ₘ tt = 0 := by rw [hr, h0, h1]; simp
  rw [← hdec, hrr, zero_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

theorem OMA.solution : type_of% @OMA.S_mo_223769.main := by
  have e : Fib ≃+* Rs := RingEquiv.ofBijective e0 ⟨e0_inj, e0_surj⟩
  have : Nontrivial Fib := e.toEquiv.nontrivial
  let f : Rs →+* Fib :=
    { toFun := e.symm, map_one' := e.symm.map_one, map_mul' := e.symm.map_mul,
      map_zero' := e.symm.map_zero, map_add' := e.symm.map_add }
  let f' : Fib →+* Rs :=
    { toFun := e, map_one' := e.map_one, map_mul' := e.map_mul,
      map_zero' := e.map_zero, map_add' := e.map_add }
  refine ⟨Pic.mapRingHom (S := Fib) f (Submodule.unitsToPic Rs (Polynomial ℚ) Iu), ?_⟩
  intro g hg Bg _ _ _ φ hφ N hN
  have hM : Pic.mapRingHom (S := Fib) f (Submodule.unitsToPic Rs (Polynomial ℚ) Iu) ≠ 1 := by
    intro h
    apply Pic_Rs_ne
    have h2 := congrArg (Pic.mapRingHom (S := Rs) f') h
    rw [Pic.mapRingHom_mapRingHom, map_one] at h2
    have h3 : f'.comp f = RingHom.id _ := RingHom.ext fun x => e.apply_symm_apply x
    rw [h3, Pic.mapRingHom_id_apply] at h2
    exact h2
  have hgt : aeval tt g ≠ 0 := by
    intro h0
    have h1 : Ideal.Quotient.mk (Ideal.span {tt}) (aeval tt g) = 0 := by rw [h0, map_zero]
    have h2 : Ideal.Quotient.mk (Ideal.span {tt}) (aeval tt g) = (algebraMap ℚ Fib : ℚ →+* Fib) (g.eval 0) := by
      have := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℚ (Ideal.span {tt}) : B →ₐ[ℚ] Fib) tt g
      have h3 : Ideal.Quotient.mkₐ ℚ (Ideal.span {tt}) tt = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [h3] at this
      have h4 : (aeval (0 : Fib)) g = (algebraMap ℚ Fib : ℚ →+* Fib) (g.eval 0) := by
        rw [aeval_def, eval₂_at_zero, coeff_zero_eq_eval_zero]
      rw [← h4]
      exact this.symm
    rw [h2] at h1
    exact hg ((map_eq_zero_iff _ (algebraMap ℚ Fib).injective).mp h1)
  have : IsDomain Bg := IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (aeval tt g)) Bg
    (powers_le_nonZeroDivisors_of_noZeroDivisors hgt)
  have : UniqueFactorizationMonoid Bg :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (aeval tt g)) Bg
  have hN1 : N = 1 := Subsingleton.elim _ _
  rw [hN1, map_one] at hN
  exact hM hN.symm

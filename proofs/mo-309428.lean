import OMAStatements.S_mo_309428
import Mathlib

namespace OMA.P_mo_309428

open scoped TensorProduct
open Matrix

section Helpers

lemma no_sq_zero_ideal_of_isSemisimpleRing {R : Type*} [Ring R] [IsSemisimpleRing R]
    (I : TwoSidedIdeal R) (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) : I = ⊥ := by
  let L : Submodule R R :=
    { carrier := I
      add_mem' := fun ha hb => I.add_mem ha hb
      zero_mem' := I.zero_mem
      smul_mem' := fun r _ hx => I.mul_mem_left r _ hx }
  have hcomp : ComplementedLattice (Submodule R R) :=
    (isSemisimpleModule_iff R R).mp inferInstance
  obtain ⟨K, hLK⟩ := hcomp.exists_isCompl L
  have h1 : (1 : R) ∈ L ⊔ K := hLK.sup_eq_top ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp h1 with ⟨a, ha, y, hy, hay⟩
  ext z
  simp only [TwoSidedIdeal.mem_bot]
  constructor
  · intro hz
    have hza : z * a = 0 := hI z hz a ha
    have hz1 : z * 1 = z * a + z * y := by rw [← mul_add, hay]
    rw [mul_one, hza, zero_add] at hz1
    have hL : z * y ∈ L := I.mul_mem_right z y hz
    have hK : z * y ∈ K := K.smul_mem z hy
    have hbot : z * y ∈ L ⊓ K := ⟨hL, hK⟩
    rw [hLK.inf_eq_bot, Submodule.mem_bot] at hbot
    rw [hz1, hbot]
  · intro hz
    rw [hz]
    exact I.zero_mem

lemma no_central_sq_zero_of_isSemisimpleRing {R : Type*} [Ring R] [IsSemisimpleRing R]
    (z : R) (hz_comm : ∀ r : R, z * r = r * z) (hz_sq : z * z = 0) : z = 0 := by
  let L : Submodule R R := Submodule.span R {z}
  have hcomp : ComplementedLattice (Submodule R R) :=
    (isSemisimpleModule_iff R R).mp inferInstance
  obtain ⟨K, hLK⟩ := hcomp.exists_isCompl L
  have h1 : (1 : R) ∈ L ⊔ K := hLK.sup_eq_top ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp h1 with ⟨a, ha, y, hy, hay⟩
  rcases Submodule.mem_span_singleton.mp ha with ⟨r, rfl⟩
  have hz1 : z * 1 = z * (r • z + y) := by rw [hay]
  rw [mul_one, mul_add, smul_eq_mul] at hz1
  have hza : z * (r * z) = 0 := by
    rw [← mul_assoc, hz_comm r, mul_assoc, hz_sq, mul_zero]
  rw [hza, zero_add] at hz1
  have hL : z * y ∈ L := by
    rw [hz_comm y]
    exact Submodule.mem_span_singleton.mpr ⟨y, rfl⟩
  have hK : z * y ∈ K := K.smul_mem z hy
  have hbot : z * y ∈ L ⊓ K := ⟨hL, hK⟩
  rw [hLK.inf_eq_bot, Submodule.mem_bot] at hbot
  rw [hz1, hbot]

noncomputable def tensorMatrixRingEquiv (k E : Type) [Field k] [Field E] [Algebra k E]
    (n : Type) [Fintype n] [DecidableEq n] :
    (E ⊗[k] Matrix n n k) ≃+* Matrix n n E := by
  let f₁ : E →ₐ[k] Matrix n n E := (Algebra.ofId E (Matrix n n E)).restrictScalars k
  let f₂ : Matrix n n k →ₐ[k] Matrix n n E :=
    { toFun := fun M i j => algebraMap k E (M i j)
      map_one' := by
        ext i j
        simp only [Matrix.one_apply]
        split_ifs <;> simp
      map_mul' := fun M N => by
        ext i j
        change algebraMap k E (∑ x, M i x * N x j) =
          ∑ x, algebraMap k E (M i x) * algebraMap k E (N x j)
        simp [map_sum, map_mul]
      map_zero' := by ext i j; simp
      map_add' := fun M N => by
        ext i j
        change algebraMap k E (M i j + N i j) =
          algebraMap k E (M i j) + algebraMap k E (N i j)
        simp [map_add]
      commutes' := fun c => by
        ext i j
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp }
  have hf₁ : ∀ (e : E) (i j : n), f₁ e i j = if i = j then e else 0 := by
    intro e i j
    simp [f₁, Algebra.ofId, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
  have hf₂ : ∀ (M : Matrix n n k) (i j : n), f₂ M i j = algebraMap k E (M i j) := fun _ _ _ => rfl
  let fwd : (E ⊗[k] Matrix n n k) →ₐ[k] Matrix n n E :=
    Algebra.TensorProduct.lift f₁ f₂ (fun e M => by
      ext i j
      simp [Matrix.mul_apply, hf₁, hf₂, mul_comm])
  have hfwd_tmul : ∀ (e : E) (M : Matrix n n k) (i j : n),
      fwd (e ⊗ₜ[k] M) i j = e * algebraMap k E (M i j) := by
    intro e M i j
    simp only [fwd]
    change (f₁ e * f₂ M) i j = e * algebraMap k E (M i j)
    simp [Matrix.mul_apply, hf₁, hf₂]
  refine RingEquiv.ofBijective fwd.toRingHom ⟨?_, ?_⟩
  · let inv : Matrix n n E → E ⊗[k] Matrix n n k :=
      fun M => ∑ i : n, ∑ j : n, (M i j) ⊗ₜ[k] (Matrix.single i j (1 : k))
    have hleft : ∀ x : E ⊗[k] Matrix n n k, inv (fwd x) = x := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp [inv, map_zero]
      | tmul e M =>
        simp only [inv, hfwd_tmul]
        have hM : M = ∑ i : n, ∑ j : n, (M i j) • Matrix.single i j (1 : k) := by
          ext a b
          simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
            mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b]
            · simp
            · intro j _ hjb; simp [hjb]
            · intro hb; exact (hb (Finset.mem_univ b)).elim
          · intro i _ hia; simp [hia]
          · intro ha; exact (ha (Finset.mem_univ a)).elim
        conv_rhs => rw [hM]
        simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hsmul : e * algebraMap k E (M i j) = M i j • e := by
          rw [Algebra.smul_def, mul_comm]
        rw [hsmul]
        rfl
      | add x y hx hy =>
        have hinv : ∀ a b, inv (a + b) = inv a + inv b := fun a b => by
          simp [inv, TensorProduct.add_tmul, Finset.sum_add_distrib]
        rw [map_add, hinv, hx, hy]
    exact Function.LeftInverse.injective hleft
  · intro M
    refine ⟨∑ i : n, ∑ j : n, (M i j) ⊗ₜ[k] (Matrix.single i j (1 : k)), ?_⟩
    ext a b
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [map_sum]
    simp only [Matrix.sum_apply]
    have hinner : ∀ i : n, (fwd (∑ j : n, M i j ⊗ₜ[k] Matrix.single i j 1)) a b =
        ∑ j : n, M i j * algebraMap k E (Matrix.single i j (1 : k) a b) := by
      intro i
      rw [map_sum]
      simp [Matrix.sum_apply, hfwd_tmul]
    simp_rw [hinner, Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [hjb]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    · intro i _ hia; simp [hia]
    · intro ha; exact (ha (Finset.mem_univ a)).elim

lemma coeff_mul_max {R : Type*} [Semiring R] (p q : Polynomial R) {m : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ m) :
    (p * q).coeff (m + m) = p.coeff m * q.coeff m := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, m)]
  · intro x hx hne
    have hsum : x.1 + x.2 = m + m := by simpa using hx
    by_cases h1 : m < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · have h2 : m < x.2 := by
        by_contra hle
        apply hne
        ext <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  · intro hm
    exfalso
    exact hm (by simp)

lemma surjective_of_inj_finrank_eq {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (hinj : Function.Injective f) (hfin : Module.finrank K V = Module.finrank K W) :
    Function.Surjective f := by
  have hrange : LinearMap.range f = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← (LinearEquiv.ofInjective f hinj).finrank_eq, hfin]
  intro w
  have hw : w ∈ LinearMap.range f := hrange.symm ▸ Submodule.mem_top
  exact LinearMap.mem_range.mp hw

end Helpers

section Fields

noncomputable abbrev k₀ := RatFunc (ZMod 2)
noncomputable abbrev k := RatFunc k₀

noncomputable def u₀ : k₀ := RatFunc.X
noncomputable def u : k := RatFunc.C u₀
noncomputable def t : k := RatFunc.X

lemma two_eq_zero_k₀ : (2 : k₀) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) k₀) 2]
  have : (2 : ZMod 2) = 0 := by decide
  rw [this, map_zero]

lemma two_eq_zero_k : (2 : k) = 0 := by
  rw [← map_ofNat (algebraMap k₀ k) 2, two_eq_zero_k₀, map_zero]

lemma add_self_eq_zero_k (x : k) : x + x = 0 := by
  rw [← two_mul, two_eq_zero_k, zero_mul]

lemma u₀_ne_zero : u₀ ≠ 0 := RatFunc.X_ne_zero
lemma u_ne_zero : u ≠ 0 := by simpa [u] using u₀_ne_zero
lemma t_ne_zero : t ≠ 0 := RatFunc.X_ne_zero

lemma alg_k0_inj : Function.Injective (algebraMap (Polynomial (ZMod 2)) k₀) :=
  RatFunc.algebraMap_injective (ZMod 2)

lemma alg_k_inj : Function.Injective (algebraMap (Polynomial k₀) k) :=
  RatFunc.algebraMap_injective k₀

lemma mul_denom_eq_num_k0 (x : k₀) :
    x * algebraMap (Polynomial (ZMod 2)) k₀ (RatFunc.denom x) =
      algebraMap (Polynomial (ZMod 2)) k₀ (RatFunc.num x) := by
  have h := RatFunc.num_div_denom x
  have hd : algebraMap (Polynomial (ZMod 2)) k₀ (RatFunc.denom x) ≠ 0 := by
    simpa using alg_k0_inj.ne (RatFunc.denom_ne_zero x)
  conv_lhs => arg 1; rw [← h]
  exact div_mul_cancel₀ _ hd

lemma mul_denom_eq_num_k (x : k) :
    x * algebraMap (Polynomial k₀) k (RatFunc.denom x) =
      algebraMap (Polynomial k₀) k (RatFunc.num x) := by
  have h := RatFunc.num_div_denom x
  have hd : algebraMap (Polynomial k₀) k (RatFunc.denom x) ≠ 0 := by
    simpa using alg_k_inj.ne (RatFunc.denom_ne_zero x)
  conv_lhs => arg 1; rw [← h]
  exact div_mul_cancel₀ _ hd

lemma zmod2_ne_zero_eq_one (z : ZMod 2) (hz : z ≠ 0) : z = 1 := by
  revert hz z; decide

lemma quad_ne_zero_k₀ (a b : k₀) (hab : a ≠ 0 ∨ b ≠ 0) :
    a ^ 2 + a * b + u₀ * b ^ 2 ≠ 0 := by
  by_cases hb : b = 0
  · subst hb
    rcases hab with ha | h0
    · simpa using pow_ne_zero 2 ha
    · exact (h0 rfl).elim
  · intro hz_ab
    let c : k₀ := a / b
    have hc : c ^ 2 + c + u₀ = 0 := by
      have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
      have : (c ^ 2 + c + u₀) * b ^ 2 = a ^ 2 + a * b + u₀ * b ^ 2 := by
        dsimp [c]; field_simp [hb]
      rw [hz_ab] at this
      exact (mul_eq_zero.mp this).resolve_right hb2
    let f : Polynomial (ZMod 2) := RatFunc.num c
    let g : Polynomial (ZMod 2) := RatFunc.denom c
    have hg : g ≠ 0 := RatFunc.denom_ne_zero c
    have hcg := mul_denom_eq_num_k0 c
    have hpoly : f ^ 2 + f * g + Polynomial.X * g ^ 2 = 0 := by
      apply alg_k0_inj
      rw [map_zero]
      have hc' : (c * algebraMap (Polynomial (ZMod 2)) k₀ g) ^ 2 +
          (c * algebraMap (Polynomial (ZMod 2)) k₀ g) * algebraMap (Polynomial (ZMod 2)) k₀ g +
          u₀ * (algebraMap (Polynomial (ZMod 2)) k₀ g) ^ 2 = 0 := by
        calc _ = (c ^ 2 + c + u₀) * (algebraMap (Polynomial (ZMod 2)) k₀ g) ^ 2 := by ring
          _ = 0 := by rw [hc, zero_mul]
      rw [hcg] at hc'
      simpa [u₀, RatFunc.algebraMap_X, map_add, map_mul, map_pow] using hc'
    have hfg_eq : f ^ 2 + f * g = Polynomial.X * g ^ 2 := by
      have h2 : ∀ p : Polynomial (ZMod 2), p + p = 0 := fun p => by
        ext i; simp; exact CharTwo.add_self_eq_zero _
      have hadd := congrArg (· + Polynomial.X * g ^ 2) hpoly
      simp only [add_assoc, zero_add] at hadd
      rw [h2 (Polynomial.X * g ^ 2), add_zero] at hadd
      exact hadd
    have hdeg_rhs : (Polynomial.X * g ^ 2).natDegree = 1 + 2 * g.natDegree := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hg),
        Polynomial.natDegree_X, Polynomial.natDegree_pow]
    by_cases hf : f = 0
    · rw [hf] at hfg_eq
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero] at hfg_eq
      exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hg) hfg_eq.symm
    · rcases lt_trichotomy f.natDegree g.natDegree with hlt | heq | hgt
      · have h1 : (f ^ 2 + f * g).natDegree < 1 + 2 * g.natDegree := by
          have d1 : (f ^ 2).natDegree ≤ 2 * g.natDegree - 1 := by
            rw [Polynomial.natDegree_pow]; omega
          have d2 : (f * g).natDegree ≤ 2 * g.natDegree - 1 := by
            rw [Polynomial.natDegree_mul hf hg]; omega
          have d3 := Polynomial.natDegree_add_le (f ^ 2) (f * g)
          omega
        rw [hfg_eq, hdeg_rhs] at h1
        exact Nat.lt_irrefl _ h1
      · by_cases hz : f ^ 2 + f * g = 0
        · rw [hz] at hfg_eq
          exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hg) hfg_eq.symm
        · have hle : (f ^ 2 + f * g).natDegree ≤ 2 * g.natDegree := by
            have d1 : (f ^ 2).natDegree = 2 * g.natDegree := by rw [Polynomial.natDegree_pow, heq]
            have d2 : (f * g).natDegree = 2 * g.natDegree := by rw [Polynomial.natDegree_mul hf hg, heq]; omega
            exact (Polynomial.natDegree_add_le (f ^ 2) (f * g)).trans (max_le d1.le d2.le)
          have hcoeff : (f ^ 2 + f * g).coeff (2 * g.natDegree) = 0 := by
            rw [Polynomial.coeff_add, two_mul]
            have c1 : (f ^ 2).coeff (g.natDegree + g.natDegree) = f.coeff g.natDegree * f.coeff g.natDegree := by
              rw [sq]; exact coeff_mul_max f f heq.le heq.le
            have c2 : (f * g).coeff (g.natDegree + g.natDegree) = f.coeff g.natDegree * g.coeff g.natDegree :=
              coeff_mul_max f g heq.le le_rfl
            rw [c1, c2]
            have fl : f.coeff g.natDegree = 1 := by
              rw [← heq]
              exact zmod2_ne_zero_eq_one _ (Polynomial.leadingCoeff_ne_zero.mpr hf)
            have gl : g.coeff g.natDegree = 1 :=
              zmod2_ne_zero_eq_one _ (Polynomial.leadingCoeff_ne_zero.mpr hg)
            rw [fl, gl]; decide
          have hne_deg : (f ^ 2 + f * g).natDegree ≠ 2 * g.natDegree := by
            intro hd
            have hlc := Polynomial.leadingCoeff_ne_zero.mpr hz
            rw [Polynomial.leadingCoeff, hd, hcoeff] at hlc
            exact hlc rfl
          have hdeg_lhs : (f ^ 2 + f * g).natDegree < 2 * g.natDegree := lt_of_le_of_ne hle hne_deg
          rw [hfg_eq, hdeg_rhs] at hdeg_lhs
          omega
      · have hdeg_lhs : (f ^ 2 + f * g).natDegree = 2 * f.natDegree := by
          have d1 : (f ^ 2).natDegree = 2 * f.natDegree := Polynomial.natDegree_pow (p := f) (n := 2)
          have d2 : (f * g).natDegree < (f ^ 2).natDegree := by
            rw [Polynomial.natDegree_mul hf hg, d1]; omega
          rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt d2, d1]
        have heq_deg := congrArg Polynomial.natDegree hfg_eq
        rw [hdeg_lhs, hdeg_rhs] at heq_deg
        omega

lemma t_not_sq (a : k) : a ^ 2 ≠ t := by
  intro ha
  let f : Polynomial k₀ := RatFunc.num a
  let g : Polynomial k₀ := RatFunc.denom a
  have hg : g ≠ 0 := RatFunc.denom_ne_zero a
  have hag := mul_denom_eq_num_k a
  have hpoly : f ^ 2 = Polynomial.X * g ^ 2 := by
    apply alg_k_inj
    have h1 : (a * algebraMap (Polynomial k₀) k g) ^ 2 =
        t * (algebraMap (Polynomial k₀) k g) ^ 2 := by
      calc (a * algebraMap (Polynomial k₀) k g) ^ 2 = a ^ 2 * (algebraMap (Polynomial k₀) k g) ^ 2 := by ring
        _ = t * (algebraMap (Polynomial k₀) k g) ^ 2 := by rw [ha]
    rw [hag] at h1
    simpa [t, RatFunc.algebraMap_X, map_pow, map_mul] using h1
  by_cases hf : f = 0
  · rw [hf] at hpoly
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hpoly
    exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hg) hpoly.symm
  · have hdeg := congrArg Polynomial.natDegree hpoly
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hg),
      Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
    omega

lemma poly_quad_ne_zero_and_natDegree (p q : Polynomial k₀) (hpq : p ≠ 0 ∨ q ≠ 0) :
    let Q := p ^ 2 + p * q + Polynomial.C u₀ * q ^ 2
    Q ≠ 0 ∧ Q.natDegree = 2 * max p.natDegree q.natDegree := by
  intro Q
  set m := max p.natDegree q.natDegree
  have hle_p : p.natDegree ≤ m := le_max_left _ _
  have hle_q : q.natDegree ≤ m := le_max_right _ _
  have hcoeff : Q.coeff (2 * m) = p.coeff m ^ 2 + p.coeff m * q.coeff m + u₀ * q.coeff m ^ 2 := by
    dsimp [Q]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, two_mul]
    have c1 : (p ^ 2).coeff (m + m) = p.coeff m ^ 2 := by
      rw [sq, coeff_mul_max p p hle_p hle_p, ← sq]
    have c2 : (p * q).coeff (m + m) = p.coeff m * q.coeff m :=
      coeff_mul_max p q hle_p hle_q
    have c3 : (q ^ 2).coeff (m + m) = q.coeff m ^ 2 := by
      rw [sq, coeff_mul_max q q hle_q hle_q, ← sq]
    rw [c1, c2, c3]
  have hab : p.coeff m ≠ 0 ∨ q.coeff m ≠ 0 := by
    rcases le_total p.natDegree q.natDegree with hpq_le | hqp_le
    · have hm : m = q.natDegree := max_eq_right hpq_le
      by_cases hq0 : q = 0
      · left
        have hp0 : p ≠ 0 := by rcases hpq with h | h; exact h; exact (h hq0).elim
        have hm0 : m = 0 := by rw [hm, hq0, Polynomial.natDegree_zero]
        have hp_deg : p.natDegree = 0 := by rw [hq0, Polynomial.natDegree_zero] at hpq_le; omega
        rw [hm0, ← hp_deg]
        exact Polynomial.leadingCoeff_ne_zero.mpr hp0
      · right; rw [hm]
        exact Polynomial.leadingCoeff_ne_zero.mpr hq0
    · have hm : m = p.natDegree := max_eq_left hqp_le
      by_cases hp0 : p = 0
      · right
        have hq0 : q ≠ 0 := by rcases hpq with h | h; exact (h hp0).elim; exact h
        have hm0 : m = 0 := by rw [hm, hp0, Polynomial.natDegree_zero]
        have hq_deg : q.natDegree = 0 := by rw [hp0, Polynomial.natDegree_zero] at hqp_le; omega
        rw [hm0, ← hq_deg]
        exact Polynomial.leadingCoeff_ne_zero.mpr hq0
      · left; rw [hm]
        exact Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hne_coeff : Q.coeff (2 * m) ≠ 0 := by
    rw [hcoeff]
    exact quad_ne_zero_k₀ _ _ hab
  have hQ_ne : Q ≠ 0 := fun h => hne_coeff (by rw [h, Polynomial.coeff_zero])
  have hQ_le : Q.natDegree ≤ 2 * m := by
    dsimp [Q]
    have d1 : (p ^ 2).natDegree ≤ 2 * m := by rw [Polynomial.natDegree_pow]; omega
    have d2 : (p * q).natDegree ≤ 2 * m := by
      by_cases hp0 : p = 0
      · simp [hp0]
      · by_cases hq0 : q = 0
        · simp [hq0]
        · rw [Polynomial.natDegree_mul hp0 hq0]; omega
    have d3 : (Polynomial.C u₀ * q ^ 2).natDegree ≤ 2 * m := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · rw [Polynomial.natDegree_C_mul u₀_ne_zero, Polynomial.natDegree_pow]; omega
    exact (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le d1 d2)) d3)
  have hQ_ge : 2 * m ≤ Q.natDegree := Polynomial.le_natDegree_of_ne_zero hne_coeff
  exact ⟨hQ_ne, le_antisymm hQ_le hQ_ge⟩

private lemma norm_ring_id {F : Type*} [CommRing F] (a b c d u' t' dk' : F) :
    ((a ^ 2 + a * b + u' * b ^ 2) + t' * (c ^ 2 + c * d + u' * d ^ 2)) * dk' ^ 2 =
    ((a * dk') ^ 2 + (a * dk') * (b * dk') + u' * (b * dk') ^ 2) +
    t' * ((c * dk') ^ 2 + (c * dk') * (d * dk') + u' * (d * dk') ^ 2) := by ring

lemma norm_ne_zero (x₀ x₁ x₂ x₃ : k) (hx : x₀ ≠ 0 ∨ x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) :
    (x₀ ^ 2 + x₀ * x₁ + u * x₁ ^ 2) + t * (x₂ ^ 2 + x₂ * x₃ + u * x₃ ^ 2) ≠ 0 := by
  let d₀ := RatFunc.denom x₀
  let d₁ := RatFunc.denom x₁
  let d₂ := RatFunc.denom x₂
  let d₃ := RatFunc.denom x₃
  let d := d₀ * d₁ * d₂ * d₃
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (RatFunc.denom_ne_zero x₀) (RatFunc.denom_ne_zero x₁)) (RatFunc.denom_ne_zero x₂))
    (RatFunc.denom_ne_zero x₃)
  let p₀ : Polynomial k₀ := RatFunc.num x₀ * (d₁ * d₂ * d₃)
  let p₁ : Polynomial k₀ := RatFunc.num x₁ * (d₀ * d₂ * d₃)
  let p₂ : Polynomial k₀ := RatFunc.num x₂ * (d₀ * d₁ * d₃)
  let p₃ : Polynomial k₀ := RatFunc.num x₃ * (d₀ * d₁ * d₂)
  let dk : k := algebraMap (Polynomial k₀) k d
  have hdk : dk ≠ 0 := by simpa [dk] using alg_k_inj.ne hd
  have hx0 : x₀ * dk = algebraMap (Polynomial k₀) k p₀ := by
    dsimp [dk, p₀, d, d₀, d₁, d₂, d₃]
    have hmul : algebraMap (Polynomial k₀) k (RatFunc.denom x₀ * RatFunc.denom x₁ *
        RatFunc.denom x₂ * RatFunc.denom x₃) =
        algebraMap (Polynomial k₀) k (RatFunc.denom x₀) *
        algebraMap (Polynomial k₀) k (RatFunc.denom x₁ * RatFunc.denom x₂ * RatFunc.denom x₃) := by
      simp only [map_mul]; ring
    rw [hmul, ← mul_assoc, mul_denom_eq_num_k x₀, ← map_mul]
  have hx1 : x₁ * dk = algebraMap (Polynomial k₀) k p₁ := by
    dsimp [dk, p₁, d, d₀, d₁, d₂, d₃]
    have hmul : algebraMap (Polynomial k₀) k (RatFunc.denom x₀ * RatFunc.denom x₁ *
        RatFunc.denom x₂ * RatFunc.denom x₃) =
        algebraMap (Polynomial k₀) k (RatFunc.denom x₁) *
        algebraMap (Polynomial k₀) k (RatFunc.denom x₀ * RatFunc.denom x₂ * RatFunc.denom x₃) := by
      simp only [map_mul]; ring
    rw [hmul, ← mul_assoc, mul_denom_eq_num_k x₁, ← map_mul]
  have hx2 : x₂ * dk = algebraMap (Polynomial k₀) k p₂ := by
    dsimp [dk, p₂, d, d₀, d₁, d₂, d₃]
    have hmul : algebraMap (Polynomial k₀) k (RatFunc.denom x₀ * RatFunc.denom x₁ *
        RatFunc.denom x₂ * RatFunc.denom x₃) =
        algebraMap (Polynomial k₀) k (RatFunc.denom x₂) *
        algebraMap (Polynomial k₀) k (RatFunc.denom x₀ * RatFunc.denom x₁ * RatFunc.denom x₃) := by
      simp only [map_mul]; ring
    rw [hmul, ← mul_assoc, mul_denom_eq_num_k x₂, ← map_mul]
  have hx3 : x₃ * dk = algebraMap (Polynomial k₀) k p₃ := by
    dsimp [dk, p₃, d, d₀, d₁, d₂, d₃]
    have hmul : algebraMap (Polynomial k₀) k (RatFunc.denom x₀ * RatFunc.denom x₁ *
        RatFunc.denom x₂ * RatFunc.denom x₃) =
        algebraMap (Polynomial k₀) k (RatFunc.denom x₃) *
        algebraMap (Polynomial k₀) k (RatFunc.denom x₀ * RatFunc.denom x₁ * RatFunc.denom x₂) := by
      simp only [map_mul]; ring
    rw [hmul, ← mul_assoc, mul_denom_eq_num_k x₃, ← map_mul]
  intro hzero
  have hpoly : (p₀ ^ 2 + p₀ * p₁ + Polynomial.C u₀ * p₁ ^ 2) +
      Polynomial.X * (p₂ ^ 2 + p₂ * p₃ + Polynomial.C u₀ * p₃ ^ 2) = 0 := by
    apply alg_k_inj
    rw [map_zero]
    have hmul : ((x₀ ^ 2 + x₀ * x₁ + u * x₁ ^ 2) + t * (x₂ ^ 2 + x₂ * x₃ + u * x₃ ^ 2)) * dk ^ 2 = 0 := by
      rw [hzero, zero_mul]
    have hu : u = algebraMap (Polynomial k₀) k (Polynomial.C u₀) := by simp [u]
    have ht : t = algebraMap (Polynomial k₀) k Polynomial.X := by simp [t, RatFunc.algebraMap_X]
    rw [norm_ring_id x₀ x₁ x₂ x₃ u t dk, hx0, hx1, hx2, hx3, hu, ht] at hmul
    simpa only [map_add, map_mul, map_pow] using hmul
  have hp_nz : p₀ ≠ 0 ∨ p₁ ≠ 0 ∨ p₂ ≠ 0 ∨ p₃ ≠ 0 := by
    rcases hx with h | h | h | h
    · left; intro hp0; apply h; apply mul_right_cancel₀ hdk; rw [hx0, hp0, map_zero, zero_mul]
    · right; left; intro hp1; apply h; apply mul_right_cancel₀ hdk; rw [hx1, hp1, map_zero, zero_mul]
    · right; right; left; intro hp2; apply h; apply mul_right_cancel₀ hdk; rw [hx2, hp2, map_zero, zero_mul]
    · right; right; right; intro hp3; apply h; apply mul_right_cancel₀ hdk; rw [hx3, hp3, map_zero, zero_mul]
  by_cases h01 : p₀ = 0 ∧ p₁ = 0
  · have h23 : p₂ ≠ 0 ∨ p₃ ≠ 0 := by
      rcases hp_nz with h | h | h | h
      · exact absurd h01.1 h
      · exact absurd h01.2 h
      · left; exact h
      · right; exact h
    have hQ₁ : p₀ ^ 2 + p₀ * p₁ + Polynomial.C u₀ * p₁ ^ 2 = 0 := by simp [h01.1, h01.2]
    have hQ₂ := (poly_quad_ne_zero_and_natDegree p₂ p₃ h23).1
    rw [hQ₁, zero_add] at hpoly
    exact mul_ne_zero Polynomial.X_ne_zero hQ₂ hpoly
  · have h01' : p₀ ≠ 0 ∨ p₁ ≠ 0 := not_and_or.mp h01
    obtain ⟨hQ₁, hd₁⟩ := poly_quad_ne_zero_and_natDegree p₀ p₁ h01'
    by_cases h23 : p₂ = 0 ∧ p₃ = 0
    · have hQ₂ : p₂ ^ 2 + p₂ * p₃ + Polynomial.C u₀ * p₃ ^ 2 = 0 := by simp [h23.1, h23.2]
      rw [hQ₂, mul_zero, add_zero] at hpoly
      exact hQ₁ hpoly
    · have h23' : p₂ ≠ 0 ∨ p₃ ≠ 0 := not_and_or.mp h23
      obtain ⟨hQ₂, hd₂⟩ := poly_quad_ne_zero_and_natDegree p₂ p₃ h23'
      have heq_neg : p₀ ^ 2 + p₀ * p₁ + Polynomial.C u₀ * p₁ ^ 2 =
          -(Polynomial.X * (p₂ ^ 2 + p₂ * p₃ + Polynomial.C u₀ * p₃ ^ 2)) :=
        eq_neg_of_add_eq_zero_left hpoly
      have hdeg := congrArg Polynomial.natDegree heq_neg
      rw [Polynomial.natDegree_neg, Polynomial.natDegree_mul Polynomial.X_ne_zero hQ₂,
        Polynomial.natDegree_X, hd₁, hd₂] at hdeg
      omega

noncomputable def fL : Polynomial k := Polynomial.X ^ 2 - Polynomial.C t

lemma fL_natDegree : fL.natDegree = 2 := by
  dsimp [fL]
  compute_degree!

lemma fL_monic : fL.Monic := Polynomial.monic_X_pow_sub_C t (by decide)

lemma fL_ne_zero : fL ≠ 0 := fL_monic.ne_zero

lemma fL_irred : Irreducible fL := by
  refine ⟨?_, ?_⟩
  · intro h
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit h
    rw [fL_natDegree] at hdeg
    exact absurd hdeg (by decide)
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => fL_ne_zero (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => fL_ne_zero (by rw [hab, h, mul_zero])
    have hdeg := congrArg Polynomial.natDegree hab
    rw [fL_natDegree, Polynomial.natDegree_mul ha0 hb0] at hdeg
    rcases Nat.lt_trichotomy a.natDegree 1 with ha_lt | ha_eq | ha_gt
    · left
      have ha_zero : a.natDegree = 0 := by omega
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree ha0, ha_zero]; rfl)
    · exfalso
      have hroot : ∃ r : k, a.IsRoot r := by
        have hlc : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
        refine ⟨-a.coeff 0 / a.leadingCoeff, ?_⟩
        have ha_eq1 : a = Polynomial.C a.leadingCoeff * Polynomial.X + Polynomial.C (a.coeff 0) := by
          ext n
          rcases n with _ | _ | n
          · simp
          · change a.coeff 1 = (Polynomial.C a.leadingCoeff * Polynomial.X + Polynomial.C (a.coeff 0)).coeff 1
            simp [Polynomial.leadingCoeff, ha_eq]
          · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
              Polynomial.coeff_C]
            have hgt : a.natDegree < n + 2 := by omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        have hr_def : ∀ r : k, r = -a.coeff 0 / a.leadingCoeff → a.IsRoot r := by
          intro r hr
          rw [Polynomial.IsRoot, ha_eq1, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C, hr,
            mul_div_cancel₀ _ hlc, neg_add_cancel]
        exact hr_def _ rfl
      rcases hroot with ⟨r, hr⟩
      have hfr : fL.IsRoot r := by
        rw [Polynomial.IsRoot, hab, Polynomial.eval_mul, hr, zero_mul]
      simp only [Polynomial.IsRoot, fL, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hfr
      exact t_not_sq r hfr
    · right
      have hb_zero : b.natDegree = 0 := by omega
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hb0, hb_zero]; rfl)

instance : Fact (Irreducible fL) := ⟨fL_irred⟩

noncomputable abbrev L := AdjoinRoot fL

noncomputable def s : L := AdjoinRoot.root fL

lemma s_sq : s ^ 2 = algebraMap k L t := by
  have h : s ^ 2 - algebraMap k L t = 0 := by
    have hmk : s = AdjoinRoot.mk fL Polynomial.X := rfl
    have hof : algebraMap k L t = AdjoinRoot.mk fL (Polynomial.C t) := rfl
    rw [hmk, hof, ← map_pow, ← map_sub]
    exact AdjoinRoot.mk_self
  exact sub_eq_zero.mp h

lemma two_eq_zero_L : (2 : L) = 0 := by
  rw [← map_ofNat (algebraMap k L) 2, two_eq_zero_k, map_zero]

lemma add_self_eq_zero_L (x : L) : x + x = 0 := by
  rw [← two_mul, two_eq_zero_L, zero_mul]

noncomputable def pbL : PowerBasis k L := AdjoinRoot.powerBasis fL_ne_zero

lemma pbL_dim : pbL.dim = 2 := by
  dsimp [pbL]
  rw [AdjoinRoot.powerBasis_dim, fL_natDegree]

instance : FiniteDimensional k L := Module.Finite.of_basis pbL.basis

lemma finrank_L : Module.finrank k L = 2 := by
  rw [pbL.finrank, pbL_dim]

lemma pbL_b0 : pbL.basis ⟨0, by rw [pbL_dim]; decide⟩ = (1 : L) := by
  rw [pbL.basis_eq_pow]; simp

lemma pbL_b1 : pbL.basis ⟨1, by rw [pbL_dim]; decide⟩ = s := by
  rw [pbL.basis_eq_pow]; simp [pbL, AdjoinRoot.powerBasis_gen, s]

lemma L_basis_eq (x : L) : ∃ a b : k, x = a • 1 + b • s := by
  let e : Fin pbL.dim ≃ Fin 2 := finCongr pbL_dim
  refine ⟨pbL.basis.repr x (e.symm 0), pbL.basis.repr x (e.symm 1), ?_⟩
  have hsum := pbL.basis.sum_repr x
  have heq : (∑ i : Fin pbL.dim, (pbL.basis.repr x i) • pbL.basis i) =
      ∑ j : Fin 2, (pbL.basis.repr x (e.symm j)) • pbL.basis (e.symm j) :=
    Fintype.sum_equiv e _ (fun j => (pbL.basis.repr x (e.symm j)) • pbL.basis (e.symm j))
      (fun i => by simp)
  rw [heq, Fin.sum_univ_two] at hsum
  have h0 : pbL.basis (e.symm 0) = 1 := by
    have : e.symm 0 = ⟨0, by rw [pbL_dim]; decide⟩ := by ext; simp [e]
    rw [this, pbL_b0]
  have h1 : pbL.basis (e.symm 1) = s := by
    have : e.symm 1 = ⟨1, by rw [pbL_dim]; decide⟩ := by ext; simp [e]
    rw [this, pbL_b1]
  rw [h0, h1] at hsum
  exact hsum.symm

lemma L_basis_inj {a b : k} (h : a • (1 : L) + b • s = 0) : a = 0 ∧ b = 0 := by
  have h' : a • pbL.basis ⟨0, by rw [pbL_dim]; decide⟩ +
      b • pbL.basis ⟨1, by rw [pbL_dim]; decide⟩ = 0 := by
    rwa [pbL_b0, pbL_b1]
  have h0 := congrArg (fun z => pbL.basis.repr z ⟨0, by rw [pbL_dim]; decide⟩) h'
  have h1 := congrArg (fun z => pbL.basis.repr z ⟨1, by rw [pbL_dim]; decide⟩) h'
  simp only [map_add, map_smul, map_zero, Module.Basis.repr_self, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at h0 h1
  simp only [Fin.ext_iff] at h0 h1
  norm_num at h0 h1
  exact ⟨h0, h1⟩

noncomputable def coeff₀ : L →ₗ[k] k :=
  pbL.basis.coord ⟨0, by rw [pbL_dim]; decide⟩

noncomputable def coeff₁ : L →ₗ[k] k :=
  pbL.basis.coord ⟨1, by rw [pbL_dim]; decide⟩

lemma coeff₀_one : coeff₀ 1 = 1 := by
  rw [coeff₀, ← pbL_b0, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp

lemma coeff₀_s : coeff₀ s = 0 := by
  rw [coeff₀, ← pbL_b1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp [Fin.ext_iff]

lemma coeff₁_one : coeff₁ 1 = 0 := by
  rw [coeff₁, ← pbL_b0, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp [Fin.ext_iff]

lemma coeff₁_s : coeff₁ s = 1 := by
  rw [coeff₁, ← pbL_b1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp

end Fields

section Quaternion

noncomputable abbrev M2L := Matrix (Fin 2) (Fin 2) L

noncomputable def I₀ : M2L := !![0, algebraMap k L u; 1, 1]
noncomputable def J₀ : M2L := !![s, s; 0, s]
noncomputable def K₀ : M2L := I₀ * J₀

lemma mat2_char2 (x : L) : x + x = 0 := add_self_eq_zero_L x

lemma I₀_sq : I₀ * I₀ = I₀ + u • (1 : M2L) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [I₀, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_two, smul_eq_mul] <;>
    simp [Algebra.smul_def, mat2_char2] <;>
    try exact add_comm _ _

lemma J₀_sq : J₀ * J₀ = t • (1 : M2L) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [J₀, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_two, smul_eq_mul]
  · simp [Algebra.smul_def, ← sq, s_sq]
  · simp [mat2_char2]
  · simp
  · simp [Algebra.smul_def, ← sq, s_sq]

lemma J₀_mul_I₀ : J₀ * I₀ = K₀ + J₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [I₀, J₀, K₀, Matrix.mul_apply, Fin.sum_univ_two, mat2_char2]
  · ring

lemma I₀_mul_K₀ : I₀ * K₀ = K₀ + u • J₀ := by
  rw [K₀, ← mul_assoc, I₀_sq, add_mul, smul_mul_assoc, one_mul]

lemma K₀_mul_I₀ : K₀ * I₀ = u • J₀ := by
  calc K₀ * I₀ = (I₀ * J₀) * I₀ := rfl
    _ = I₀ * (J₀ * I₀) := by rw [mul_assoc]
    _ = I₀ * (K₀ + J₀) := by rw [J₀_mul_I₀]
    _ = I₀ * K₀ + I₀ * J₀ := by rw [mul_add]
    _ = (K₀ + u • J₀) + K₀ := by rw [I₀_mul_K₀, ← K₀]
    _ = (K₀ + K₀) + u • J₀ := by abel
    _ = u • J₀ := by
        have h2 : K₀ + K₀ = 0 := by ext i j; simp [mat2_char2]
        rw [h2, zero_add]

lemma J₀_mul_K₀ : J₀ * K₀ = t • I₀ + t • (1 : M2L) := by
  calc J₀ * K₀ = J₀ * (I₀ * J₀) := rfl
    _ = (J₀ * I₀) * J₀ := by rw [← mul_assoc]
    _ = (K₀ + J₀) * J₀ := by rw [J₀_mul_I₀]
    _ = (I₀ * J₀) * J₀ + J₀ * J₀ := by rw [add_mul, K₀]
    _ = I₀ * (J₀ * J₀) + J₀ * J₀ := by rw [mul_assoc]
    _ = I₀ * (t • (1 : M2L)) + t • (1 : M2L) := by rw [J₀_sq]
    _ = t • I₀ + t • (1 : M2L) := by rw [mul_smul_comm, mul_one]

lemma K₀_mul_J₀ : K₀ * J₀ = t • I₀ := by
  rw [K₀, mul_assoc, J₀_sq, mul_smul_comm, mul_one]

lemma K₀_sq : K₀ * K₀ = (u * t) • (1 : M2L) := by
  calc K₀ * K₀ = I₀ * (J₀ * K₀) := by rw [K₀, mul_assoc]
    _ = I₀ * (t • I₀ + t • (1 : M2L)) := by rw [J₀_mul_K₀]
    _ = t • (I₀ * I₀) + t • I₀ := by rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one]
    _ = t • (I₀ + u • (1 : M2L)) + t • I₀ := by rw [I₀_sq]
    _ = (t • I₀ + t • I₀) + t • (u • (1 : M2L)) := by rw [smul_add]; abel
    _ = (u * t) • (1 : M2L) := by
        have h2 : t • I₀ + t • I₀ = 0 := by ext i j; simp [mat2_char2]
        rw [h2, zero_add, smul_smul, mul_comm]

private lemma quat_mul_helper {R' A' : Type*} [CommRing R'] [Ring A'] [Algebra R' A']
    (u' t' : R') (i j k_elt : A')
    (hi2 : i * i = i + u' • 1) (hj2 : j * j = t' • 1) (hji : j * i = k_elt + j)
    (hik : i * k_elt = k_elt + u' • j) (hki : k_elt * i = u' • j)
    (hjk : j * k_elt = t' • i + t' • 1) (hkj : k_elt * j = t' • i)
    (hk2 : k_elt * k_elt = (u' * t') • 1) (hij : i * j = k_elt)
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : R') :
    (a₀ • (1 : A') + a₁ • i + a₂ • j + a₃ • k_elt) *
      (b₀ • (1 : A') + b₁ • i + b₂ • j + b₃ • k_elt) =
    (a₀ * b₀ + u' * a₁ * b₁ + t' * a₂ * (b₂ + b₃) + u' * t' * a₃ * b₃) • (1 : A') +
    (a₀ * b₁ + a₁ * (b₀ + b₁) + t' * a₂ * b₃ + t' * a₃ * b₂) • i +
    (a₀ * b₂ + u' * a₁ * b₃ + a₂ * (b₀ + b₁) + u' * a₃ * b₁) • j +
    (a₀ * b₃ + a₁ * (b₂ + b₃) + a₂ * b₁ + a₃ * b₀) • k_elt := by
  have hrow0 : (a₀ • (1 : A')) * (b₀ • (1 : A') + b₁ • i + b₂ • j + b₃ • k_elt) =
      (a₀ * b₀) • 1 + (a₀ * b₁) • i + (a₀ * b₂) • j + (a₀ * b₃) • k_elt := by
    conv_lhs =>
      simp only [mul_add, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, mul_comm _ a₀]
  have hrow1 : (a₁ • i) * (b₀ • (1 : A') + b₁ • i + b₂ • j + b₃ • k_elt) =
      (a₁ * b₁ * u') • 1 + (a₁ * (b₀ + b₁)) • i + (a₁ * b₃ * u') • j + (a₁ * (b₂ + b₃)) • k_elt := by
    conv_lhs =>
      simp only [mul_add, smul_mul_assoc, mul_smul_comm, mul_one, hi2, hij, hik, smul_add, smul_smul]
    have h1 : b₁ * (a₁ * u') = a₁ * b₁ * u' := by ring
    have h2 : b₀ * a₁ + b₁ * a₁ = a₁ * (b₀ + b₁) := by ring
    have h3 : b₃ * (a₁ * u') = a₁ * b₃ * u' := by ring
    have h4 : b₂ * a₁ + b₃ * a₁ = a₁ * (b₂ + b₃) := by ring
    rw [← h1, ← h2, ← h3, ← h4]
    simp only [add_smul]
    abel
  have hrow2 : (a₂ • j) * (b₀ • (1 : A') + b₁ • i + b₂ • j + b₃ • k_elt) =
      (a₂ * (b₂ + b₃) * t') • 1 + (a₂ * b₃ * t') • i + (a₂ * (b₀ + b₁)) • j + (a₂ * b₁) • k_elt := by
    conv_lhs =>
      simp only [mul_add, smul_mul_assoc, mul_smul_comm, mul_one, hji, hj2, hjk, smul_add, smul_smul]
    have h1 : b₂ * (a₂ * t') + b₃ * (a₂ * t') = a₂ * (b₂ + b₃) * t' := by ring
    have h2 : b₃ * (a₂ * t') = a₂ * b₃ * t' := by ring
    have h3 : b₀ * a₂ + b₁ * a₂ = a₂ * (b₀ + b₁) := by ring
    have h4 : b₁ * a₂ = a₂ * b₁ := by ring
    rw [← h1, ← h2, ← h3, ← h4]
    simp only [add_smul]
    abel
  have hrow3 : (a₃ • k_elt) * (b₀ • (1 : A') + b₁ • i + b₂ • j + b₃ • k_elt) =
      (a₃ * b₃ * (u' * t')) • 1 + (a₃ * b₂ * t') • i + (a₃ * b₁ * u') • j + (a₃ * b₀) • k_elt := by
    conv_lhs =>
      simp only [mul_add, smul_mul_assoc, mul_smul_comm, mul_one, hki, hkj, hk2, smul_smul]
    have h1 : b₃ * (a₃ * (u' * t')) = a₃ * b₃ * (u' * t') := by ring
    have h2 : b₂ * (a₃ * t') = a₃ * b₂ * t' := by ring
    have h3 : b₁ * (a₃ * u') = a₃ * b₁ * u' := by ring
    have h4 : b₀ * a₃ = a₃ * b₀ := by ring
    rw [← h1, ← h2, ← h3, ← h4]
    abel
  rw [add_mul, add_mul, add_mul, hrow0, hrow1, hrow2, hrow3]
  have hc0 : a₀ * b₀ + a₁ * b₁ * u' + a₂ * (b₂ + b₃) * t' + a₃ * b₃ * (u' * t') =
      a₀ * b₀ + u' * a₁ * b₁ + t' * a₂ * (b₂ + b₃) + u' * t' * a₃ * b₃ := by ring
  have hc1 : a₀ * b₁ + a₁ * (b₀ + b₁) + a₂ * b₃ * t' + a₃ * b₂ * t' =
      a₀ * b₁ + a₁ * (b₀ + b₁) + t' * a₂ * b₃ + t' * a₃ * b₂ := by ring
  have hc2 : a₀ * b₂ + a₁ * b₃ * u' + a₂ * (b₀ + b₁) + a₃ * b₁ * u' =
      a₀ * b₂ + u' * a₁ * b₃ + a₂ * (b₀ + b₁) + u' * a₃ * b₁ := by ring
  rw [← hc0, ← hc1, ← hc2]
  simp only [add_smul]
  abel

lemma D_mul_formula (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : k) :
    (a₀ • (1 : M2L) + a₁ • I₀ + a₂ • J₀ + a₃ • K₀) *
      (b₀ • (1 : M2L) + b₁ • I₀ + b₂ • J₀ + b₃ • K₀) =
    (a₀ * b₀ + u * a₁ * b₁ + t * a₂ * (b₂ + b₃) + u * t * a₃ * b₃) • (1 : M2L) +
    (a₀ * b₁ + a₁ * (b₀ + b₁) + t * a₂ * b₃ + t * a₃ * b₂) • I₀ +
    (a₀ * b₂ + u * a₁ * b₃ + a₂ * (b₀ + b₁) + u * a₃ * b₁) • J₀ +
    (a₀ * b₃ + a₁ * (b₂ + b₃) + a₂ * b₁ + a₃ * b₀) • K₀ :=
  quat_mul_helper u t I₀ J₀ K₀ I₀_sq J₀_sq J₀_mul_I₀ I₀_mul_K₀ K₀_mul_I₀
    J₀_mul_K₀ K₀_mul_J₀ K₀_sq rfl a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃

noncomputable def D_ring : Subalgebra k M2L where
  carrier := {M : M2L | ∃ x₀ x₁ x₂ x₃ : k, M = x₀ • 1 + x₁ • I₀ + x₂ • J₀ + x₃ • K₀}
  mul_mem' := by
    rintro A B ⟨a₀, a₁, a₂, a₃, rfl⟩ ⟨b₀, b₁, b₂, b₃, rfl⟩
    exact ⟨_, _, _, _, D_mul_formula a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃⟩
  one_mem' := ⟨1, 0, 0, 0, by simp⟩
  add_mem' := by
    rintro A B ⟨a₀, a₁, a₂, a₃, rfl⟩ ⟨b₀, b₁, b₂, b₃, rfl⟩
    refine ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, a₃ + b₃, ?_⟩
    simp only [add_smul]; abel
  zero_mem' := ⟨0, 0, 0, 0, by simp⟩
  algebraMap_mem' c := ⟨c, 0, 0, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩

noncomputable def iD : D_ring := ⟨I₀, ⟨0, 1, 0, 0, by simp⟩⟩
noncomputable def jD : D_ring := ⟨J₀, ⟨0, 0, 1, 0, by simp⟩⟩
noncomputable def kD : D_ring := ⟨K₀, ⟨0, 0, 0, 1, by simp⟩⟩

lemma D_basis_inj {x₀ x₁ x₂ x₃ : k}
    (h : x₀ • (1 : D_ring) + x₁ • iD + x₂ • jD + x₃ • kD = 0) :
    x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 := by
  have hM : x₀ • (1 : M2L) + x₁ • I₀ + x₂ • J₀ + x₃ • K₀ = 0 :=
    congrArg Subtype.val h
  have h10 := congrArg (fun M : M2L => M 1 0) hM
  have hk0 : K₀ 1 0 = s := by
    simp [K₀, I₀, J₀, Matrix.mul_apply, mat2_char2]
  have hI10 : I₀ 1 0 = 1 := by simp [I₀]
  have hJ10 : J₀ 1 0 = 0 := by simp [J₀]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
    smul_eq_mul, one_ne_zero, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
    hk0, hI10, hJ10] at h10
  have hx13 : x₁ = 0 ∧ x₃ = 0 := L_basis_inj (by simpa [Algebra.smul_def] using h10)
  rcases hx13 with ⟨rfl, rfl⟩
  simp only [zero_smul, add_zero] at hM
  have h00 := congrArg (fun M : M2L => M 0 0) hM
  have hJ00 : J₀ 0 0 = s := by simp [J₀]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
    smul_eq_mul, ↓reduceIte, hJ00] at h00
  have hx02 : x₀ = 0 ∧ x₂ = 0 := L_basis_inj (by simpa [Algebra.smul_def] using h00)
  exact ⟨hx02.1, rfl, hx02.2, rfl⟩

noncomputable def bD_vecs : Fin 4 → D_ring := ![1, iD, jD, kD]

noncomputable def bD : Module.Basis (Fin 4) k D_ring :=
  Module.Basis.mk
    (v := bD_vecs)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc' : c 0 • (1 : D_ring) + c 1 • iD + c 2 • jD + c 3 • kD = 0 := by
        simpa [bD_vecs, Fin.sum_univ_four, add_assoc] using hc
      obtain ⟨h0, h1, h2, h3⟩ := D_basis_inj hc'
      fin_cases i <;> assumption)
    (by
      intro x _
      rcases x with ⟨M, x₀, x₁, x₂, x₃, rfl⟩
      have hx : (⟨x₀ • 1 + x₁ • I₀ + x₂ • J₀ + x₃ • K₀, ⟨x₀, x₁, x₂, x₃, rfl⟩⟩ : D_ring) =
          x₀ • (1 : D_ring) + x₁ • iD + x₂ • jD + x₃ • kD := by
        ext; simp [iD, jD, kD]
      rw [hx]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))

instance : Module.Finite k D_ring := Module.Finite.of_basis bD

lemma finrank_D : Module.finrank k D_ring = 4 := by
  rw [Module.finrank_eq_card_basis bD, Fintype.card_fin]

lemma D_div (x : D_ring) (hx : x ≠ 0) : ∃ y : D_ring, y * x = 1 ∧ x * y = 1 := by
  rcases x with ⟨M, x₀, x₁, x₂, x₃, rfl⟩
  have hnz : x₀ ≠ 0 ∨ x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    apply hx
    ext; simp
  set N : k := (x₀ ^ 2 + x₀ * x₁ + u * x₁ ^ 2) + t * (x₂ ^ 2 + x₂ * x₃ + u * x₃ ^ 2)
  have hN : N ≠ 0 := norm_ne_zero x₀ x₁ x₂ x₃ hnz
  let y₀ := N⁻¹ * (x₀ + x₁)
  let y₁ := N⁻¹ * x₁
  let y₂ := N⁻¹ * x₂
  let y₃ := N⁻¹ * x₃
  let yM : M2L := y₀ • 1 + y₁ • I₀ + y₂ • J₀ + y₃ • K₀
  refine ⟨⟨yM, y₀, y₁, y₂, y₃, rfl⟩, ?_, ?_⟩
  · ext i j
    change (yM * (x₀ • 1 + x₁ • I₀ + x₂ • J₀ + x₃ • K₀)) i j = (1 : M2L) i j
    have hmul := D_mul_formula y₀ y₁ y₂ y₃ x₀ x₁ x₂ x₃
    have hc0 : y₀ * x₀ + u * y₁ * x₁ + t * y₂ * (x₂ + x₃) + u * t * y₃ * x₃ = 1 := by
      dsimp [y₀, y₁, y₂, y₃]
      have : (N⁻¹ * (x₀ + x₁)) * x₀ + u * (N⁻¹ * x₁) * x₁ + t * (N⁻¹ * x₂) * (x₂ + x₃) +
          u * t * (N⁻¹ * x₃) * x₃ = N⁻¹ * N := by
        dsimp [N]; ring
      rw [this, inv_mul_cancel₀ hN]
    have hc1 : y₀ * x₁ + y₁ * (x₀ + x₁) + t * y₂ * x₃ + t * y₃ * x₂ = 0 := by
      dsimp [y₀, y₁, y₂, y₃]
      have : (N⁻¹ * (x₀ + x₁)) * x₁ + (N⁻¹ * x₁) * (x₀ + x₁) + t * (N⁻¹ * x₂) * x₃ +
          t * (N⁻¹ * x₃) * x₂ =
          N⁻¹ * ((x₀ * x₁ + x₀ * x₁) + (x₁ * x₁ + x₁ * x₁) + (t * x₂ * x₃ + t * x₂ * x₃)) := by
        ring
      rw [this]
      simp only [add_self_eq_zero_k, add_zero, mul_zero]
    have hc2 : y₀ * x₂ + u * y₁ * x₃ + y₂ * (x₀ + x₁) + u * y₃ * x₁ = 0 := by
      dsimp [y₀, y₁, y₂, y₃]
      have : (N⁻¹ * (x₀ + x₁)) * x₂ + u * (N⁻¹ * x₁) * x₃ + (N⁻¹ * x₂) * (x₀ + x₁) +
          u * (N⁻¹ * x₃) * x₁ =
          N⁻¹ * ((x₀ * x₂ + x₀ * x₂) + (x₁ * x₂ + x₁ * x₂) + (u * x₁ * x₃ + u * x₁ * x₃)) := by
        ring
      rw [this]
      simp only [add_self_eq_zero_k, add_zero, mul_zero]
    have hc3 : y₀ * x₃ + y₁ * (x₂ + x₃) + y₂ * x₁ + y₃ * x₀ = 0 := by
      dsimp [y₀, y₁, y₂, y₃]
      have : (N⁻¹ * (x₀ + x₁)) * x₃ + (N⁻¹ * x₁) * (x₂ + x₃) + (N⁻¹ * x₂) * x₁ +
          (N⁻¹ * x₃) * x₀ =
          N⁻¹ * ((x₀ * x₃ + x₀ * x₃) + (x₁ * x₃ + x₁ * x₃) + (x₁ * x₂ + x₁ * x₂)) := by
        ring
      rw [this]
      simp only [add_self_eq_zero_k, add_zero, mul_zero]
    rw [hmul, hc0, hc1, hc2, hc3]
    simp
  · ext i j
    change ((x₀ • 1 + x₁ • I₀ + x₂ • J₀ + x₃ • K₀) * yM) i j = (1 : M2L) i j
    have hmul := D_mul_formula x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃
    have hc0 : x₀ * y₀ + u * x₁ * y₁ + t * x₂ * (y₂ + y₃) + u * t * x₃ * y₃ = 1 := by
      dsimp [y₀, y₁, y₂, y₃]
      have : x₀ * (N⁻¹ * (x₀ + x₁)) + u * x₁ * (N⁻¹ * x₁) + t * x₂ * (N⁻¹ * x₂ + N⁻¹ * x₃) +
          u * t * x₃ * (N⁻¹ * x₃) = N⁻¹ * N := by
        dsimp [N]; ring
      rw [this, inv_mul_cancel₀ hN]
    have hc1 : x₀ * y₁ + x₁ * (y₀ + y₁) + t * x₂ * y₃ + t * x₃ * y₂ = 0 := by
      dsimp [y₀, y₁, y₂, y₃]
      have : x₀ * (N⁻¹ * x₁) + x₁ * (N⁻¹ * (x₀ + x₁) + N⁻¹ * x₁) + t * x₂ * (N⁻¹ * x₃) +
          t * x₃ * (N⁻¹ * x₂) =
          N⁻¹ * ((x₀ * x₁ + x₀ * x₁) + (x₁ * x₁ + x₁ * x₁) + (t * x₂ * x₃ + t * x₂ * x₃)) := by
        ring
      rw [this]
      simp only [add_self_eq_zero_k, add_zero, mul_zero]
    have hc2 : x₀ * y₂ + u * x₁ * y₃ + x₂ * (y₀ + y₁) + u * x₃ * y₁ = 0 := by
      dsimp [y₀, y₁, y₂, y₃]
      have : x₀ * (N⁻¹ * x₂) + u * x₁ * (N⁻¹ * x₃) + x₂ * (N⁻¹ * (x₀ + x₁) + N⁻¹ * x₁) +
          u * x₃ * (N⁻¹ * x₁) =
          N⁻¹ * ((x₀ * x₂ + x₀ * x₂) + (x₁ * x₂ + x₁ * x₂) + (u * x₁ * x₃ + u * x₁ * x₃)) := by
        ring
      rw [this]
      simp only [add_self_eq_zero_k, add_zero, mul_zero]
    have hc3 : x₀ * y₃ + x₁ * (y₂ + y₃) + x₂ * y₁ + x₃ * y₀ = 0 := by
      dsimp [y₀, y₁, y₂, y₃]
      have : x₀ * (N⁻¹ * x₃) + x₁ * (N⁻¹ * x₂ + N⁻¹ * x₃) + x₂ * (N⁻¹ * x₁) +
          x₃ * (N⁻¹ * (x₀ + x₁)) =
          N⁻¹ * ((x₀ * x₃ + x₀ * x₃) + (x₁ * x₃ + x₁ * x₃) + (x₁ * x₂ + x₁ * x₂)) := by
        ring
      rw [this]
      simp only [add_self_eq_zero_k, add_zero, mul_zero]
    rw [hmul, hc0, hc1, hc2, hc3]
    simp

lemma D_separable : OMA.S_mo_309428.IsSeparableAlgebra k D_ring := by
  intro E _ _
  let R := E ⊗[k] D_ring
  let bE : Module.Basis (Fin 4) E R := bD.baseChange E
  have hfin : FiniteDimensional E R := Module.Finite.of_basis bE
  have hart : IsArtinianRing R := isArtinian_of_tower E inferInstance
  let iR : R := (1 : E) ⊗ₜ[k] iD
  let jR : R := (1 : E) ⊗ₜ[k] jD
  let kR : R := (1 : E) ⊗ₜ[k] kD
  have h2E : (2 : E) = 0 := by
    rw [← map_ofNat (algebraMap k E) 2, two_eq_zero_k, map_zero]
  have h2R : ∀ r : R, r + r = 0 := fun r => by
    rw [← two_smul E r, h2E, zero_smul]
  have h2N : ∀ r : R, (2 : ℕ) • r = 0 := fun r => by
    rw [two_nsmul]; exact h2R r
  have hsmul_tmul : ∀ (c : k) (x : D_ring), (1 : E) ⊗ₜ[k] (c • x) = (algebraMap k E c) • ((1 : E) ⊗ₜ[k] x) := by
    intro c x
    rw [← TensorProduct.smul_tmul]
    have h1 : c • (1 : E) = (algebraMap k E c) • (1 : E) := by
      rw [Algebra.smul_def, smul_eq_mul, mul_one]
    rw [h1]
    rfl
  have hiR_sq : iR * iR = iR + (algebraMap k E u) • (1 : R) := by
    dsimp [iR]
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have hD : iD * iD = iD + u • (1 : D_ring) := by
      ext a b; exact congrArg (fun M : M2L => M a b) I₀_sq
    rw [hD, TensorProduct.tmul_add, hsmul_tmul]
    rfl
  have hjR_sq : jR * jR = (algebraMap k E t) • (1 : R) := by
    dsimp [jR]
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have hD : jD * jD = t • (1 : D_ring) := by
      ext a b; exact congrArg (fun M : M2L => M a b) J₀_sq
    rw [hD, hsmul_tmul]
    rfl
  have hjR_iR : jR * iR = kR + jR := by
    dsimp [jR, iR, kR]
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have hD : jD * iD = kD + jD := by
      ext a b; exact congrArg (fun M : M2L => M a b) J₀_mul_I₀
    rw [hD, TensorProduct.tmul_add]
  have hiR_jR : iR * jR = kR := by
    dsimp [iR, jR, kR]
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rfl
  have hiR_kR : iR * kR = kR + (algebraMap k E u) • jR := by
    rw [← hiR_jR, ← mul_assoc, hiR_sq, add_mul, smul_mul_assoc, one_mul]
  have hkR_iR : kR * iR = (algebraMap k E u) • jR := by
    calc kR * iR = (iR * jR) * iR := by rw [hiR_jR]
      _ = iR * (jR * iR) := by rw [mul_assoc]
      _ = iR * (kR + jR) := by rw [hjR_iR]
      _ = iR * kR + iR * jR := by rw [mul_add]
      _ = (kR + (algebraMap k E u) • jR) + kR := by rw [hiR_kR, hiR_jR]
      _ = (kR + kR) + (algebraMap k E u) • jR := by abel
      _ = (algebraMap k E u) • jR := by rw [h2R, zero_add]
  have hjR_kR : jR * kR = (algebraMap k E t) • iR + (algebraMap k E t) • (1 : R) := by
    calc jR * kR = jR * (iR * jR) := by rw [hiR_jR]
      _ = (jR * iR) * jR := by rw [← mul_assoc]
      _ = (kR + jR) * jR := by rw [hjR_iR]
      _ = (iR * jR) * jR + jR * jR := by rw [add_mul, hiR_jR]
      _ = iR * (jR * jR) + jR * jR := by rw [mul_assoc]
      _ = iR * ((algebraMap k E t) • (1 : R)) + (algebraMap k E t) • (1 : R) := by rw [hjR_sq]
      _ = (algebraMap k E t) • iR + (algebraMap k E t) • (1 : R) := by rw [mul_smul_comm, mul_one]
  have hkR_jR : kR * jR = (algebraMap k E t) • iR := by
    rw [← hiR_jR, mul_assoc, hjR_sq, mul_smul_comm, mul_one]
  have htE : algebraMap k E t ≠ 0 := by
    simpa using (RingHom.injective (algebraMap k E)).ne t_ne_zero
  let jR_inv : R := (algebraMap k E t)⁻¹ • jR
  have hjR_comm : jR_inv * jR = 1 := by
    dsimp [jR_inv]
    rw [smul_mul_assoc, hjR_sq, smul_smul, inv_mul_cancel₀ htE, one_smul]
  have hsimple_ord : IsSimpleOrder (TwoSidedIdeal R) :=
    { exists_pair_ne := ⟨⊥, ⊤, by
        intro hbot_top
        have h10 : (1 : R) = 0 := by
          have hmem : (1 : R) ∈ (⊥ : TwoSidedIdeal R) := by rw [hbot_top]; trivial
          simpa only [TwoSidedIdeal.mem_bot] using hmem
        have h0 := congrArg (fun z => (bE.repr z) 0) h10
        have hb0 : bE 0 = (1 : R) := by
          dsimp [bE]
          erw [Module.Basis.baseChange_apply]
          simp only [bD, Module.Basis.coe_mk, bD_vecs]
          exact Algebra.TensorProduct.one_def.symm
        rw [← hb0, Module.Basis.repr_self] at h0
        simp at h0⟩
      eq_bot_or_eq_top := by
        intro I
        by_cases hI : I = ⊥
        · left; exact hI
        · right
          have hex : ∃ x ∈ I, x ≠ 0 := by
            by_contra h
            push Not at h
            apply hI
            ext y
            exact ⟨fun hy => h y hy,
              fun hy => by simp only [TwoSidedIdeal.mem_bot] at hy; rw [hy]; exact I.zero_mem⟩
          rcases hex with ⟨x, hxI, hx0⟩
          set x₀ := bE.repr x 0
          set x₁ := bE.repr x 1
          set x₂ := bE.repr x 2
          set x₃ := bE.repr x 3
          have hx_eq : x = x₀ • 1 + x₁ • iR + x₂ • jR + x₃ • kR := by
            have hs := bE.sum_repr x
            have h0 : bE 0 = 1 := by
              dsimp [bE]
              erw [Module.Basis.baseChange_apply]
              simp only [bD, Module.Basis.coe_mk, bD_vecs]
              exact Algebra.TensorProduct.one_def.symm
            have h1 : bE 1 = iR := by
              dsimp [bE]
              erw [Module.Basis.baseChange_apply]
              simp [bD, bD_vecs, iR]
            have h2 : bE 2 = jR := by
              dsimp [bE]
              erw [Module.Basis.baseChange_apply]
              simp [bD, bD_vecs, jR]
            have h3 : bE 3 = kR := by
              dsimp [bE]
              erw [Module.Basis.baseChange_apply]
              simp [bD, bD_vecs, kR]
            rw [Fin.sum_univ_four, h0, h1, h2, h3] at hs
            simpa [x₀, x₁, x₂, x₃, add_assoc] using hs.symm
          have hnz : x₀ ≠ 0 ∨ x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0 := by
            by_contra h
            push Not at h
            apply hx0
            rw [hx_eq, h.1, h.2.1, h.2.2.1, h.2.2.2]
            simp
          have h1_mem : (1 : R) ∈ I := by
            let c₁ : R := iR * x + x * iR
            have hc₁_mem : c₁ ∈ I := I.add_mem (I.mul_mem_left iR x hxI) (I.mul_mem_right x iR hxI)
            have hc₁_eq : c₁ = x₂ • jR + x₃ • kR := by
              have hl : iR * x = x₀ • iR + x₁ • (iR * iR) + x₂ • kR +
                  (x₃ • kR + x₃ • ((algebraMap k E u) • jR)) := by
                conv_lhs => rw [hx_eq]
                simp only [mul_add, mul_smul_comm, mul_one, hiR_jR, hiR_kR, smul_add]
              have hr : x * iR = x₀ • iR + x₁ • (iR * iR) + (x₂ • kR + x₂ • jR) +
                  x₃ • ((algebraMap k E u) • jR) := by
                conv_lhs => rw [hx_eq]
                simp only [add_mul, smul_mul_assoc, one_mul, hjR_iR, hkR_iR, smul_add]
              calc c₁ = iR * x + x * iR := rfl
                _ = (x₀ • iR + x₀ • iR) + (x₁ • (iR * iR) + x₁ • (iR * iR)) +
                    (x₂ • kR + x₂ • kR) +
                    (x₃ • ((algebraMap k E u) • jR) + x₃ • ((algebraMap k E u) • jR)) +
                    (x₂ • jR + x₃ • kR) := by rw [hl, hr]; abel
                _ = x₂ • jR + x₃ • kR := by simp only [h2R, zero_add]
            by_cases hx3 : x₃ ≠ 0
            · let c₂ : R := jR * c₁ + c₁ * jR
              have hc₂_mem : c₂ ∈ I := I.add_mem (I.mul_mem_left jR c₁ hc₁_mem) (I.mul_mem_right c₁ jR hc₁_mem)
              have hc₂_eq : c₂ = (x₃ * algebraMap k E t) • (1 : R) := by
                have hl2 : jR * c₁ = x₂ • ((algebraMap k E t) • (1 : R)) +
                    (x₃ • ((algebraMap k E t) • iR) + x₃ • ((algebraMap k E t) • (1 : R))) := by
                  conv_lhs => rw [hc₁_eq]
                  simp only [mul_add, mul_smul_comm, hjR_sq, hjR_kR, smul_add]
                have hr2 : c₁ * jR = x₂ • ((algebraMap k E t) • (1 : R)) +
                    x₃ • ((algebraMap k E t) • iR) := by
                  conv_lhs => rw [hc₁_eq]
                  simp only [add_mul, smul_mul_assoc, hjR_sq, hkR_jR]
                calc c₂ = jR * c₁ + c₁ * jR := rfl
                  _ = (x₂ • ((algebraMap k E t) • (1 : R)) + x₂ • ((algebraMap k E t) • (1 : R))) +
                      (x₃ • ((algebraMap k E t) • iR) + x₃ • ((algebraMap k E t) • iR)) +
                      x₃ • ((algebraMap k E t) • (1 : R)) := by rw [hl2, hr2]; abel
                  _ = (x₃ * algebraMap k E t) • (1 : R) := by
                      simp only [h2R, zero_add, smul_smul]
              have hxt : x₃ * algebraMap k E t ≠ 0 := mul_ne_zero hx3 htE
              have h1 := I.mul_mem_left ((x₃ * algebraMap k E t)⁻¹ • (1 : R)) c₂ hc₂_mem
              rw [hc₂_eq, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hxt, one_smul] at h1
              exact h1
            · push Not at hx3
              by_cases hx2 : x₂ ≠ 0
              · rw [hx3, zero_smul, add_zero] at hc₁_eq
                have h1 := I.mul_mem_left (x₂⁻¹ • jR_inv) c₁ hc₁_mem
                rw [hc₁_eq, smul_mul_assoc, mul_smul_comm,
                  hjR_comm, smul_smul, inv_mul_cancel₀ hx2, one_smul] at h1
                exact h1
              · push Not at hx2
                simp only [hx2, hx3, zero_smul, add_zero] at hx_eq
                by_cases hx1 : x₁ ≠ 0
                · let c₃ : R := jR * x + x * jR
                  have hc₃_mem : c₃ ∈ I := I.add_mem (I.mul_mem_left jR x hxI) (I.mul_mem_right x jR hxI)
                  have hc₃_eq : c₃ = x₁ • jR := by
                    have hl3 : jR * x = x₀ • jR + (x₁ • kR + x₁ • jR) := by
                      conv_lhs => rw [hx_eq]
                      simp only [mul_add, mul_smul_comm, mul_one, hjR_iR, smul_add]
                    have hr3 : x * jR = x₀ • jR + x₁ • kR := by
                      conv_lhs => rw [hx_eq]
                      simp only [add_mul, smul_mul_assoc, one_mul, hiR_jR]
                    calc c₃ = jR * x + x * jR := rfl
                      _ = (x₀ • jR + x₀ • jR) + (x₁ • kR + x₁ • kR) + x₁ • jR := by
                          rw [hl3, hr3]; abel
                      _ = x₁ • jR := by simp only [h2R, zero_add]
                  have h1 := I.mul_mem_left (x₁⁻¹ • jR_inv) c₃ hc₃_mem
                  rw [hc₃_eq, smul_mul_assoc, mul_smul_comm,
                    hjR_comm, smul_smul, inv_mul_cancel₀ hx1, one_smul] at h1
                  exact h1
                · push Not at hx1
                  have hx0' : x₀ ≠ 0 := by tauto
                  rw [hx1, zero_smul, add_zero] at hx_eq
                  have h1 := I.mul_mem_left (x₀⁻¹ • (1 : R)) x hxI
                  rw [hx_eq, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hx0', one_smul] at h1
                  exact h1
          ext z
          exact ⟨fun _ => trivial, fun _ => by simpa using I.mul_mem_left z 1 h1_mem⟩ }
  haveI : IsSimpleRing R := (isSimpleRing_iff R).mpr hsimple_ord
  exact inferInstance

end Quaternion

section Counterexample

noncomputable abbrev A := Matrix (Fin 3) (Fin 3) L

lemma finiteDimensional_A : FiniteDimensional k A := by
  let e : A ≃ₗ[k] (Fin 3 → Fin 3 → L) :=
    { toFun := fun M i j => M i j
      invFun := fun f i j => f i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Module.Finite.equiv e.symm

lemma L_not_in_sep_subalgebra (T : Subalgebra k A) (hT : OMA.S_mo_309428.IsSeparableAlgebra k T)
    (x e : T) (hx_comm : ∀ y : T, x * y = y * x) (he_comm : ∀ y : T, e * y = y * e)
    (he_sq : e * e = e) (hex : e * x = x) (hxe : x * e = x)
    (hx_sq : x * x = t • e) (i₀ j₀ : Fin 3)
    (he_entry : coeff₁ ((e : A) i₀ j₀) = 0) (hx_entry : coeff₁ ((x : A) i₀ j₀) ≠ 0) :
    False := by
  have hsem : IsSemisimpleRing (L ⊗[k] T) := hT L
  let z : L ⊗[k] T := s ⊗ₜ[k] e - (1 : L) ⊗ₜ[k] x
  have h2LT : ∀ w : L ⊗[k] T, w + w = 0 := fun w => by
    rw [← two_smul L w]
    have : (2 : L) = 0 := two_eq_zero_L
    rw [this, zero_smul]
  have hz_comm : ∀ r : L ⊗[k] T, z * r = r * z := by
    intro r
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul l y =>
      dsimp [z]
      rw [sub_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_comm s l, mul_comm (1 : L) l,
        he_comm y, hx_comm y]
    | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  have hz_sq : z * z = 0 := by
    dsimp [z]
    rw [sub_mul, mul_sub, mul_sub,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      he_sq, hex, hxe, hx_sq, ← sq s, s_sq, mul_one, one_mul, one_mul]
    have ht_tmul : (algebraMap k L t) ⊗ₜ[k] e = (1 : L) ⊗ₜ[k] (t • e) := by
      have : algebraMap k L t = t • (1 : L) := by simp [Algebra.smul_def]
      rw [this, TensorProduct.smul_tmul]
    rw [ht_tmul]
    have hneg : ∀ w : L ⊗[k] T, -w = w := fun w =>
      neg_eq_iff_add_eq_zero.mpr (h2LT w)
    simp only [sub_eq_add_neg, hneg]
    calc (1 ⊗ₜ[k] (t • e) + s ⊗ₜ[k] x) + (s ⊗ₜ[k] x + 1 ⊗ₜ[k] (t • e))
        = (1 ⊗ₜ[k] (t • e) + 1 ⊗ₜ[k] (t • e)) + (s ⊗ₜ[k] x + s ⊗ₜ[k] x) := by abel
      _ = 0 := by rw [h2LT, h2LT, add_zero]
  have hz0 : z = 0 := no_central_sq_zero_of_isSemisimpleRing z hz_comm hz_sq
  let bil : L →ₗ[k] T →ₗ[k] k :=
    { toFun := fun l =>
        { toFun := fun y => coeff₀ l * coeff₁ ((y : A) i₀ j₀)
          map_add' := fun y₁ y₂ => by simp [map_add, mul_add]
          map_smul' := fun c y => by
            simp only [Subalgebra.coe_smul, Matrix.smul_apply, map_smul, smul_eq_mul,
              RingHom.id_apply]
            ring }
      map_add' := fun l₁ l₂ => by
        ext y; simp [map_add, add_mul]
      map_smul' := fun c l => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul,
          LinearMap.smul_apply, RingHom.id_apply]
        ring }
  let φ : L ⊗[k] T →ₗ[k] k := TensorProduct.lift bil
  have hφ_tmul : ∀ (l : L) (y : T), φ (l ⊗ₜ[k] y) = coeff₀ l * coeff₁ ((y : A) i₀ j₀) :=
    fun l y => TensorProduct.lift.tmul l y
  have hφ0 : φ z = 0 := by rw [hz0, map_zero]
  have hφz : φ z = - coeff₁ ((x : A) i₀ j₀) := by
    dsimp [z]
    rw [map_sub, hφ_tmul, hφ_tmul, coeff₀_s, coeff₀_one, he_entry]
    ring
  rw [hφz, neg_eq_zero] at hφ0
  exact hx_entry hφ0

noncomputable def kToA : Matrix (Fin 3) (Fin 3) k →ₐ[k] A where
  toFun M i j := algebraMap k L (M i j)
  map_one' := by
    ext i j; simp only [Matrix.one_apply]; split_ifs <;> simp
  map_mul' M N := by
    ext i j
    change algebraMap k L (∑ x, M i x * N x j) =
      ∑ x, algebraMap k L (M i x) * algebraMap k L (N x j)
    simp [map_sum, map_mul]
  map_zero' := by ext i j; simp
  map_add' M N := by
    ext i j
    change algebraMap k L (M i j + N i j) =
      algebraMap k L (M i j) + algebraMap k L (N i j)
    simp [map_add]
  commutes' c := by
    ext i j
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp

lemma kToA_inj : Function.Injective kToA := by
  intro M N h
  ext i j
  exact (RingHom.injective (algebraMap k L)) (congrArg (fun X : A => X i j) h)

noncomputable def S₁ : Subalgebra k A := kToA.range

lemma finrank_S₁ : Module.finrank k S₁ = 9 := by
  let e1 : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] S₁ := AlgEquiv.ofInjective kToA kToA_inj
  let e2 : Matrix (Fin 3) (Fin 3) k ≃ₗ[k] (Fin 3 × Fin 3 → k) :=
    { toFun := fun M p => M p.1 p.2
      invFun := fun f i j => f (i, j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e1.toLinearEquiv.finrank_eq, e2.finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_fin]

lemma S₁_separable : OMA.S_mo_309428.IsSeparableAlgebra k S₁ := by
  intro E _ _
  let e1 : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] S₁ := AlgEquiv.ofInjective kToA kToA_inj
  let eq1 : (E ⊗[k] S₁) ≃+* (E ⊗[k] Matrix (Fin 3) (Fin 3) k) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e1.symm).toRingEquiv
  let eq2 := eq1.trans (tensorMatrixRingEquiv k E (Fin 3))
  exact RingEquiv.isSemisimpleRing eq2.symm

lemma S₁_maximal : OMA.S_mo_309428.IsMaximalSeparable S₁ := by
  refine ⟨S₁_separable, ?_⟩
  intro T hST hT
  apply le_antisymm _ hST
  intro X hXT
  have hentry : ∀ i j : Fin 3, ∃ c : k, X i j = algebraMap k L c := by
    intro i j
    have hdiag : (X i j) • (1 : A) ∈ T := by
      have hsum : (∑ r : Fin 3, Matrix.single r i (1 : L) * X * Matrix.single j r (1 : L)) =
          (X i j) • (1 : A) := by
        ext a b
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp
      rw [← hsum]
      refine T.sum_mem fun r _ => T.mul_mem (T.mul_mem (hST ?_) hXT) (hST ?_)
      · refine ⟨Matrix.single r i (1 : k), ?_⟩
        ext a b
        change algebraMap k L (Matrix.single r i (1 : k) a b) = Matrix.single r i (1 : L) a b
        simp only [Matrix.single_apply]; split_ifs <;> simp
      · refine ⟨Matrix.single j r (1 : k), ?_⟩
        ext a b
        change algebraMap k L (Matrix.single j r (1 : k) a b) = Matrix.single j r (1 : L) a b
        simp only [Matrix.single_apply]; split_ifs <;> simp
    obtain ⟨a, b, hab⟩ := L_basis_eq (X i j)
    by_cases hb : b = 0
    · exact ⟨a, by rw [hab, hb, zero_smul, add_zero, Algebra.smul_def, mul_one]⟩
    · exfalso
      have hs_mem : s • (1 : A) ∈ T := by
        have h1 : (b • s) • (1 : A) = (X i j) • (1 : A) - a • (1 : A) := by
          have ha_eq : (a • (1 : L)) • (1 : A) = a • (1 : A) := by
            ext p q; simp [Matrix.smul_apply, Algebra.smul_def]
          rw [hab, add_smul, ha_eq, add_sub_cancel_left]
        have h2 : (b • s) • (1 : A) ∈ T := by
          rw [h1]
          exact T.sub_mem hdiag (T.smul_mem T.one_mem a)
        have h3 : b⁻¹ • ((b • s) • (1 : A)) = s • (1 : A) := by
          ext p q
          by_cases hpq : p = q
          · subst hpq
            simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
            rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
          · simp [hpq, Matrix.smul_apply, Matrix.one_apply]
        rw [← h3]
        exact T.smul_mem h2 b⁻¹
      have hcomm : ∀ y : T, (⟨s • (1 : A), hs_mem⟩ : T) * y = y * ⟨s • (1 : A), hs_mem⟩ := by
        intro y
        ext p q
        simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, mul_comm]
      have hsq : (⟨s • (1 : A), hs_mem⟩ : T) * ⟨s • (1 : A), hs_mem⟩ = t • (1 : T) := by
        ext p q
        change (s • (1 : A) * (s • (1 : A))) p q = (t • (1 : A)) p q
        have hsA : s • (1 : A) = Matrix.diagonal (fun _ => s) := by
          ext a b; by_cases hab : a = b <;> simp [hab, Matrix.smul_apply]
        have htA : t • (1 : A) = Matrix.diagonal (fun _ => algebraMap k L t) := by
          ext a b; by_cases hab : a = b <;> simp [hab, Matrix.smul_apply, Algebra.smul_def]
        rw [hsA, htA, Matrix.diagonal_mul_diagonal]
        simp [← sq, s_sq]
      exact L_not_in_sep_subalgebra T hT ⟨s • (1 : A), hs_mem⟩ 1 hcomm
        (fun y => by simp) (by simp) (by simp) (by simp) hsq 0 0
        (by simp [coeff₁_one]) (by simp [coeff₁_s])
  choose c hc using hentry
  refine ⟨c, ?_⟩
  ext i j
  exact (hc i j).symm

noncomputable def blockDiag : (D_ring × k) →ₐ[k] A where
  toFun p := !![p.1.1 0 0, p.1.1 0 1, 0; p.1.1 1 0, p.1.1 1 1, 0; 0, 0, algebraMap k L p.2]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Prod.fst_one, OneMemClass.coe_one, Matrix.one_apply]
  map_mul' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Subalgebra.coe_mul, Fin.sum_univ_two, map_mul] <;>
      ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [map_add]
  commutes' c := by
    have h1 : (algebraMap k (D_ring × k) c).1 = algebraMap k D_ring c := rfl
    have h2 : (algebraMap k (D_ring × k) c).2 = c := rfl
    have h3 : (algebraMap k D_ring c).1 = c • (1 : M2L) := by
      rw [Algebra.algebraMap_eq_smul_one]; rfl
    have h4 : algebraMap k A c = c • (1 : A) := Algebra.algebraMap_eq_smul_one c
    have h22 : (AdjoinRoot.of fL) c = c • (1 : L) := Algebra.algebraMap_eq_smul_one c
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h1, h2, h3, h4, h22, Matrix.smul_apply, Matrix.one_apply]

@[simp]
lemma blockDiag_00 (p : D_ring × k) : blockDiag p 0 0 = p.1.1 0 0 := rfl
@[simp]
lemma blockDiag_01 (p : D_ring × k) : blockDiag p 0 1 = p.1.1 0 1 := rfl
@[simp]
lemma blockDiag_02 (p : D_ring × k) : blockDiag p 0 2 = 0 := rfl
@[simp]
lemma blockDiag_10 (p : D_ring × k) : blockDiag p 1 0 = p.1.1 1 0 := rfl
@[simp]
lemma blockDiag_11 (p : D_ring × k) : blockDiag p 1 1 = p.1.1 1 1 := rfl
@[simp]
lemma blockDiag_12 (p : D_ring × k) : blockDiag p 1 2 = 0 := rfl
@[simp]
lemma blockDiag_20 (p : D_ring × k) : blockDiag p 2 0 = 0 := rfl
@[simp]
lemma blockDiag_21 (p : D_ring × k) : blockDiag p 2 1 = 0 := rfl
@[simp]
lemma blockDiag_22 (p : D_ring × k) : blockDiag p 2 2 = algebraMap k L p.2 := rfl

lemma blockDiag_inj : Function.Injective blockDiag := by
  rintro ⟨⟨d₁, hd₁⟩, c₁⟩ ⟨⟨d₂, hd₂⟩, c₂⟩ h
  have hM : d₁ = d₂ := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact congrArg (fun X : A => X 0 0) h
    · exact congrArg (fun X : A => X 0 1) h
    · exact congrArg (fun X : A => X 1 0) h
    · exact congrArg (fun X : A => X 1 1) h
  have hc : c₁ = c₂ :=
    (RingHom.injective (algebraMap k L)) (congrArg (fun X : A => X 2 2) h)
  subst hM; subst hc; rfl

noncomputable def S₂ : Subalgebra k A := blockDiag.range

lemma finrank_S₂ : Module.finrank k S₂ = 5 := by
  let e2 : (D_ring × k) ≃ₐ[k] S₂ := AlgEquiv.ofInjective blockDiag blockDiag_inj
  rw [← e2.toLinearEquiv.finrank_eq, Module.finrank_prod, finrank_D, Module.finrank_self]

lemma S₂_separable : OMA.S_mo_309428.IsSeparableAlgebra k S₂ := by
  intro E _ _
  let e2 : (D_ring × k) ≃ₐ[k] S₂ := AlgEquiv.ofInjective blockDiag blockDiag_inj
  let eq1 : (E ⊗[k] S₂) ≃ₐ[E] (E ⊗[k] (D_ring × k)) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e2.symm
  let eq2 : (E ⊗[k] (D_ring × k)) ≃ₐ[E] ((E ⊗[k] D_ring) × (E ⊗[k] k)) :=
    Algebra.TensorProduct.prodRight k E E D_ring k
  let eq3 : ((E ⊗[k] D_ring) × (E ⊗[k] k)) ≃ₐ[E] ((E ⊗[k] D_ring) × E) :=
    AlgEquiv.prodCongr (AlgEquiv.refl : (E ⊗[k] D_ring) ≃ₐ[E] (E ⊗[k] D_ring))
      (Algebra.TensorProduct.rid k E E)
  let eqAll : (E ⊗[k] S₂) ≃+* ((E ⊗[k] D_ring) × E) := (eq1.trans (eq2.trans eq3)).toRingEquiv
  have : IsSemisimpleRing (E ⊗[k] D_ring) := D_separable E
  exact RingEquiv.isSemisimpleRing eqAll.symm

private lemma peirce_off_diag_zero {R : Type*} [Ring R] [IsSemisimpleRing R]
    (e f : R) (hsum : e + f = 1) (hee : e * e = e) (hff : f * f = f)
    (hef : e * f = 0) (hfe : f * e = 0) (hzero : ∀ a : R, f * a * e = 0) :
    ∀ x : R, e * x * f = 0 := by
  have hsub_add : ∀ a : R, a = e * a * e + e * a * f + f * a * e + f * a * f := fun a => by
    calc a = (e + f) * a * (e + f) := by rw [hsum, one_mul, mul_one]
      _ = e * a * e + e * a * f + f * a * e + f * a * f := by
          simp only [mul_add, add_mul]; abel
  have hmulL : ∀ a z : R, e * z * f = z → e * (a * z) * f = a * z := fun a z hz => by
    have hfx : ∀ u : R, (u * f) * (e * z * f) = 0 := fun u => by
      rw [← mul_assoc (u * f) (e * z) f, ← mul_assoc (u * f) e z, mul_assoc u f e,
        hfe, mul_zero, zero_mul, zero_mul]
    calc e * (a * z) * f = e * (a * (e * z * f)) * f := by rw [hz]
      _ = e * a * (e * z) * (f * f) := by simp only [mul_assoc]
      _ = (e * a * e) * z * f := by rw [hff]; simp only [← mul_assoc]
      _ = (e * a * e) * (e * z * f) := by
          simp only [← mul_assoc]
          rw [mul_assoc (e * a) e e, hee]
      _ = (e * a * e + e * a * f + f * a * e + f * a * f) * (e * z * f) := by
          rw [add_mul, add_mul, add_mul, hzero a, zero_mul, add_zero, hfx (e * a), add_zero,
            hfx (f * a), add_zero]
      _ = a * (e * z * f) := by rw [← hsub_add a]
      _ = a * z := by rw [hz]
  have hmulR : ∀ z b : R, e * z * f = z → e * (z * b) * f = z * b := fun z b hz => by
    have hxe : ∀ u : R, (e * z * f) * (e * u) = 0 := fun u => by
      rw [mul_assoc (e * z) f (e * u), ← mul_assoc f e u, hfe, zero_mul, mul_zero]
    calc e * (z * b) * f = e * ((e * z * f) * b) * f := by rw [hz]
      _ = (e * e) * (z * f * b * f) := by simp only [mul_assoc]
      _ = (e * z * f) * (f * b * f) := by
          rw [hee]
          simp only [← mul_assoc]
          rw [mul_assoc (e * z) f f, hff]
      _ = (e * z * f) * (e * b * e + e * b * f + f * b * e + f * b * f) := by
          rw [mul_add, mul_add, mul_add, hzero b, mul_zero, add_zero]
          rw [mul_assoc e b e, hxe (b * e), zero_add]
          rw [mul_assoc e b f, hxe (b * f), zero_add]
      _ = (e * z * f) * b := by rw [← hsub_add b]
      _ = z * b := by rw [hz]
  let c : RingCon R :=
    { r := fun a b => e * (a - b) * f = a - b
      iseqv :=
        ⟨fun a => by simp only [sub_self, mul_zero, zero_mul],
         fun {a b} h => by
           have : b - a = -(a - b) := by rw [neg_sub]
           rw [this, mul_neg, neg_mul, h],
         fun {a b c} hab hbc => by
           have : a - c = (a - b) + (b - c) := by abel
           rw [this, mul_add, add_mul, hab, hbc]⟩
      add' := fun {a₁ a₂ b₁ b₂} h₁ h₂ => by
        have : (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) := by abel
        rw [this, mul_add, add_mul, h₁, h₂]
      mul' := fun {a₁ a₂ b₁ b₂} h₁ h₂ => by
        have : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by
          rw [sub_mul, mul_sub]; abel
        rw [this, mul_add, add_mul, hmulR (a₁ - a₂) b₁ h₁, hmulL a₂ (b₁ - b₂) h₂] }
  let I : TwoSidedIdeal R := { ringCon := c }
  have hI_mem : ∀ z : R, z ∈ I ↔ e * z * f = z := fun z => by
    change c z 0 ↔ e * z * f = z
    simp [c]
  have hI_sq : ∀ a ∈ I, ∀ b ∈ I, a * b = 0 := fun a ha b hb => by
    rw [hI_mem] at ha hb
    rw [← ha, ← hb]
    simp only [← mul_assoc]
    rw [mul_assoc (e * a) f e, hfe, mul_zero, zero_mul, zero_mul]
  have hI_bot : I = ⊥ := no_sq_zero_ideal_of_isSemisimpleRing I hI_sq
  intro x
  have hmem : e * x * f ∈ I := (hI_mem _).mpr (by
    simp only [← mul_assoc]
    rw [hee, mul_assoc (e * x) f f, hff])
  rw [hI_bot, TwoSidedIdeal.mem_bot] at hmem
  exact hmem

private lemma central_idempotent_of_peirce {R : Type*} [Ring R] (e f : R)
    (hsum : e + f = 1) (hee : e * e = e) (hff : f * f = f)
    (hef : e * f = 0) (hfe : f * e = 0)
    (h12 : ∀ z : R, e * z * f = 0) (h21 : ∀ z : R, f * z * e = 0) :
    (∀ z : R, e * z = z * e) ∧ (∀ z : R, f * z = z * f) := by
  have he : ∀ z : R, e * z = z * e := fun z => by
    have hz : z = e * z * e + f * z * f := by
      calc z = (e + f) * z * (e + f) := by rw [hsum, one_mul, mul_one]
        _ = e * z * e + e * z * f + f * z * e + f * z * f := by
            simp only [mul_add, add_mul]; abel
        _ = e * z * e + f * z * f := by rw [h12 z, h21 z, add_zero, add_zero]
    conv_lhs => rw [hz]
    conv_rhs => rw [hz]
    calc e * (e * z * e + f * z * f)
        = e * (e * z * e) + e * (f * z * f) := mul_add _ _ _
      _ = e * z * e := by simp only [← mul_assoc, hee, hef, zero_mul, add_zero]
      _ = (e * z * e) * e + f * z * (f * e) := by
          rw [hfe, mul_zero, add_zero, mul_assoc (e * z) e e, hee]
      _ = (e * z * e + f * z * f) * e := by rw [add_mul, mul_assoc (f * z) f e]
  refine ⟨he, fun z => ?_⟩
  have hf : f = 1 - e := eq_sub_of_add_eq' hsum
  rw [hf, sub_mul, mul_sub, one_mul, mul_one, he z]

private noncomputable def e₁A : A := blockDiag (1, 0)
private noncomputable def e₂A : A := blockDiag (0, 1)

private lemma he₁_e : ∀ i j : Fin 3, e₁A i j = if i = j ∧ i ≠ 2 then 1 else 0 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [e₁A]

private lemma he₂_e : ∀ i j : Fin 3, e₂A i j = if i = 2 ∧ j = 2 then 1 else 0 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [e₂A]

private lemma S₂_no_both_off_diag (T : Subalgebra k A) (hST : S₂ ≤ T)
    (hT : OMA.S_mo_309428.IsSeparableAlgebra k T)
    (h12 : ∃ x : T, ⟨e₁A, hST ⟨(1, 0), rfl⟩⟩ * x * ⟨e₂A, hST ⟨(0, 1), rfl⟩⟩ ≠ 0)
    (h21 : ∃ y : T, ⟨e₂A, hST ⟨(0, 1), rfl⟩⟩ * y * ⟨e₁A, hST ⟨(1, 0), rfl⟩⟩ ≠ 0) : False := by
  let e₁ : T := ⟨e₁A, hST ⟨(1, 0), rfl⟩⟩
  let e₂ : T := ⟨e₂A, hST ⟨(0, 1), rfl⟩⟩
  rcases h12 with ⟨x, hx⟩
  rcases h21 with ⟨y, hy⟩
  let v : Fin 2 → L := fun i => (e₁ * x * e₂).1 i.castSucc 2
  have hv : v ≠ 0 := by
    intro hv0
    apply hx
    ext i j
    have hv0' : x.1 0 2 = 0 ∧ x.1 1 2 = 0 := by
      have h0 : (e₁A * x.1 * e₂A) 0 2 = 0 := congrFun hv0 0
      have h1 : (e₁A * x.1 * e₂A) 1 2 = 0 := congrFun hv0 1
      simp [Matrix.mul_apply, Fin.sum_univ_three, he₁_e, he₂_e] at h0 h1
      exact ⟨h0, h1⟩
    fin_cases i <;> fin_cases j <;>
      (change (e₁A * x.1 * e₂A) _ _ = 0;
       simp [Matrix.mul_apply, Fin.sum_univ_three, he₁_e, he₂_e, hv0'.1, hv0'.2])
  let ψ₁ : D_ring →ₗ[k] (Fin 2 → L) :=
    { toFun := fun d => d.1 *ᵥ v
      map_add' := fun d₁ d₂ => by simp [Matrix.add_mulVec]
      map_smul' := fun c d => by simp [Matrix.smul_mulVec] }
  have hψ₁_inj : Function.Injective ψ₁ := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    by_contra hd0
    obtain ⟨d', hd', _⟩ := D_div d hd0
    have h1 : d'.1 *ᵥ (ψ₁ d) = 0 := by rw [hd, Matrix.mulVec_zero]
    dsimp [ψ₁] at h1
    rw [Matrix.mulVec_mulVec] at h1
    have hprod : d'.1 * d.1 = 1 := congrArg Subtype.val hd'
    rw [hprod, Matrix.one_mulVec] at h1
    exact hv h1
  have hfin_2L : Module.finrank k (Fin 2 → L) = 4 := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, finrank_L]
    rfl
  have hψ₁_fin : Module.finrank k D_ring = Module.finrank k (Fin 2 → L) := by
    rw [finrank_D, hfin_2L]
  have hψ₁_surj : Function.Surjective ψ₁ :=
    surjective_of_inj_finrank_eq ψ₁ hψ₁_inj hψ₁_fin
  let rvec : Fin 2 → L := fun j => (e₂ * y * e₁).1 2 j.castSucc
  have hrvec : rvec ≠ 0 := by
    intro hr0
    apply hy
    ext i j
    have hr0' : y.1 2 0 = 0 ∧ y.1 2 1 = 0 := by
      have h0 : (e₂A * y.1 * e₁A) 2 0 = 0 := congrFun hr0 0
      have h1 : (e₂A * y.1 * e₁A) 2 1 = 0 := congrFun hr0 1
      simp [Matrix.mul_apply, Fin.sum_univ_three, he₁_e, he₂_e] at h0 h1
      exact ⟨h0, h1⟩
    fin_cases i <;> fin_cases j <;>
      (change (e₂A * y.1 * e₁A) _ _ = 0;
       simp [Matrix.mul_apply, Fin.sum_univ_three, he₁_e, he₂_e, hr0'.1, hr0'.2])
  let ψ₂ : D_ring →ₗ[k] (Fin 2 → L) :=
    { toFun := fun d => rvec ᵥ* d.1
      map_add' := fun d₁ d₂ => by simp [Matrix.vecMul_add]
      map_smul' := fun c d => by simp [Matrix.vecMul_smul] }
  have hψ₂_inj : Function.Injective ψ₂ := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    by_contra hd0
    obtain ⟨d', _, hd'⟩ := D_div d hd0
    have h1 : (ψ₂ d) ᵥ* d'.1 = 0 := by rw [hd, Matrix.zero_vecMul]
    dsimp [ψ₂] at h1
    rw [Matrix.vecMul_vecMul] at h1
    have hprod : d.1 * d'.1 = 1 := congrArg Subtype.val hd'
    rw [hprod, Matrix.vecMul_one] at h1
    exact hrvec h1
  have hψ₂_surj : Function.Surjective ψ₂ :=
    surjective_of_inj_finrank_eq ψ₂ hψ₂_inj hψ₁_fin
  obtain ⟨du0, hdu0⟩ := hψ₁_surj ![s, 0]
  obtain ⟨du1, hdu1⟩ := hψ₁_surj ![0, s]
  obtain ⟨dv0, hdv0⟩ := hψ₂_surj ![1, 0]
  obtain ⟨dv1, hdv1⟩ := hψ₂_surj ![0, 1]
  let u₀ : T := ⟨blockDiag (du0, 0), hST ⟨(du0, 0), rfl⟩⟩ * (e₁ * x * e₂)
  let u₁ : T := ⟨blockDiag (du1, 0), hST ⟨(du1, 0), rfl⟩⟩ * (e₁ * x * e₂)
  let v₀ : T := (e₂ * y * e₁) * ⟨blockDiag (dv0, 0), hST ⟨(dv0, 0), rfl⟩⟩
  let v₁ : T := (e₂ * y * e₁) * ⟨blockDiag (dv1, 0), hST ⟨(dv1, 0), rfl⟩⟩
  have hu0_e : ∀ a b : Fin 3, u₀.1 a b = if b = 2 then (if a = 0 then s else 0) else 0 := by
    intro a b
    have h0 : du0.1 0 0 * v 0 + du0.1 0 1 * v 1 = s := by
      simpa [ψ₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hdu0 0
    have h1 : du0.1 1 0 * v 0 + du0.1 1 1 * v 1 = 0 := by
      simpa [ψ₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hdu0 1
    have hv0_eq : v 0 = x.1 0 2 := by
      simp [v, e₁, e₂, Matrix.mul_apply, Fin.sum_univ_three, he₁_e, he₂_e]
    have hv1_eq : v 1 = x.1 1 2 := by
      simp [v, e₁, e₂, Matrix.mul_apply, Fin.sum_univ_three, he₁_e, he₂_e]
    rw [hv0_eq, hv1_eq] at h0 h1
    fin_cases a <;> fin_cases b <;>
      simp [u₀, e₁, e₂, he₁_e, he₂_e, Matrix.mul_apply, Fin.sum_univ_three]
    · exact h0
    · exact h1
  have hu1_e : ∀ a b : Fin 3, u₁.1 a b = if b = 2 then (if a = 1 then s else 0) else 0 := by
    intro a b
    have h0 : du1.1 0 0 * v 0 + du1.1 0 1 * v 1 = 0 := by
      simpa [ψ₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hdu1 0
    have h1 : du1.1 1 0 * v 0 + du1.1 1 1 * v 1 = s := by
      simpa [ψ₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hdu1 1
    have hv0_eq : v 0 = x.1 0 2 := by
      simp [v, e₁, e₂, Matrix.mul_apply, Fin.sum_univ_three, he₁_e, he₂_e]
    have hv1_eq : v 1 = x.1 1 2 := by
      simp [v, e₁, e₂, Matrix.mul_apply, Fin.sum_univ_three, he₁_e, he₂_e]
    rw [hv0_eq, hv1_eq] at h0 h1
    fin_cases a <;> fin_cases b <;>
      simp [u₁, e₁, e₂, he₁_e, he₂_e, Matrix.mul_apply, Fin.sum_univ_three]
    · exact h0
    · exact h1
  have hv0_e : ∀ a b : Fin 3, v₀.1 a b = if a = 2 then (if b = 0 then 1 else 0) else 0 := by
    intro a b
    have h0 : rvec 0 * dv0.1 0 0 + rvec 1 * dv0.1 1 0 = 1 := by
      simpa [ψ₂, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun hdv0 0
    have h1 : rvec 0 * dv0.1 0 1 + rvec 1 * dv0.1 1 1 = 0 := by
      simpa [ψ₂, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun hdv0 1
    have hr0_eq : rvec 0 = y.1 2 0 := by
      simp [rvec, e₁, e₂, Matrix.mul_apply, Fin.sum_univ_three, he₁_e, he₂_e]
    have hr1_eq : rvec 1 = y.1 2 1 := by
      simp [rvec, e₁, e₂, Matrix.mul_apply, Fin.sum_univ_three, he₁_e, he₂_e]
    rw [hr0_eq, hr1_eq] at h0 h1
    fin_cases a <;> fin_cases b <;>
      simp [v₀, e₁, e₂, he₁_e, he₂_e, Matrix.mul_apply, Fin.sum_univ_three]
    · exact h0
    · exact h1
  have hv1_e : ∀ a b : Fin 3, v₁.1 a b = if a = 2 then (if b = 1 then 1 else 0) else 0 := by
    intro a b
    have h0 : rvec 0 * dv1.1 0 0 + rvec 1 * dv1.1 1 0 = 0 := by
      simpa [ψ₂, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun hdv1 0
    have h1 : rvec 0 * dv1.1 0 1 + rvec 1 * dv1.1 1 1 = 1 := by
      simpa [ψ₂, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun hdv1 1
    have hr0_eq : rvec 0 = y.1 2 0 := by
      simp [rvec, e₁, e₂, Matrix.mul_apply, Fin.sum_univ_three, he₁_e, he₂_e]
    have hr1_eq : rvec 1 = y.1 2 1 := by
      simp [rvec, e₁, e₂, Matrix.mul_apply, Fin.sum_univ_three, he₁_e, he₂_e]
    rw [hr0_eq, hr1_eq] at h0 h1
    fin_cases a <;> fin_cases b <;>
      simp [v₁, e₁, e₂, he₁_e, he₂_e, Matrix.mul_apply, Fin.sum_univ_three]
    · exact h0
    · exact h1
  have hs1_eq : (u₀ * v₀ + u₁ * v₁ + v₀ * u₀).1 = s • (1 : A) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three, hu0_e, hu1_e, hv0_e, hv1_e,
        Matrix.smul_apply, Matrix.one_apply]
  let s1 : T := u₀ * v₀ + u₁ * v₁ + v₀ * u₀
  have hcomm : ∀ z : T, s1 * z = z * s1 := by
    intro z; ext p q
    change (s1.1 * z.1) p q = (z.1 * s1.1) p q
    rw [hs1_eq]
    fin_cases p <;> fin_cases q <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, Matrix.one_apply, mul_comm]
  have hsq : s1 * s1 = t • (1 : T) := by
    ext p q
    change (s1.1 * s1.1) p q = (t • (1 : A)) p q
    rw [hs1_eq]
    have hsA : s • (1 : A) = Matrix.diagonal (fun _ => s) := by
      ext a b; by_cases hab : a = b <;> simp [hab, Matrix.smul_apply]
    have htA : t • (1 : A) = Matrix.diagonal (fun _ => algebraMap k L t) := by
      ext a b; by_cases hab : a = b <;> simp [hab, Matrix.smul_apply, Algebra.smul_def]
    rw [hsA, htA, Matrix.diagonal_mul_diagonal]
    simp [← sq, s_sq]
  have hs1_00 : s1.1 0 0 = s := by
    have h00 : s1.1 0 0 = (s • (1 : A)) 0 0 := congrArg (fun M : A => M 0 0) hs1_eq
    simpa [Matrix.smul_apply] using h00
  exact L_not_in_sep_subalgebra T hT s1 1 hcomm (fun z => by simp) (by simp)
    (by simp) (by simp) hsq 0 0 (by simp [coeff₁_one])
    (by rw [hs1_00]; simp [coeff₁_s])

private lemma S₂_le_of_off_diag_zero (T : Subalgebra k A) (hST : S₂ ≤ T)
    (hT : OMA.S_mo_309428.IsSeparableAlgebra k T)
    (he₁_sqT : (⟨e₁A, hST ⟨(1, 0), rfl⟩⟩ : T) * ⟨e₁A, hST ⟨(1, 0), rfl⟩⟩ = ⟨e₁A, hST ⟨(1, 0), rfl⟩⟩)
    (he₂_sqT : (⟨e₂A, hST ⟨(0, 1), rfl⟩⟩ : T) * ⟨e₂A, hST ⟨(0, 1), rfl⟩⟩ = ⟨e₂A, hST ⟨(0, 1), rfl⟩⟩)
    (he₁_comm : ∀ z : T, (⟨e₁A, hST ⟨(1, 0), rfl⟩⟩ : T) * z = z * ⟨e₁A, hST ⟨(1, 0), rfl⟩⟩)
    (he₂_comm : ∀ z : T, (⟨e₂A, hST ⟨(0, 1), rfl⟩⟩ : T) * z = z * ⟨e₂A, hST ⟨(0, 1), rfl⟩⟩)
    (h12 : ∀ z : T, (⟨e₁A, hST ⟨(1, 0), rfl⟩⟩ : T) * z * ⟨e₂A, hST ⟨(0, 1), rfl⟩⟩ = 0)
    (h21 : ∀ z : T, (⟨e₂A, hST ⟨(0, 1), rfl⟩⟩ : T) * z * ⟨e₁A, hST ⟨(1, 0), rfl⟩⟩ = 0) :
    T ≤ S₂ := by
  let e₁ : T := ⟨e₁A, hST ⟨(1, 0), rfl⟩⟩
  let e₂ : T := ⟨e₂A, hST ⟨(0, 1), rfl⟩⟩
  intro X hXT
  let XT : T := ⟨X, hXT⟩
  have hX_off : X 0 2 = 0 ∧ X 1 2 = 0 ∧ X 2 0 = 0 ∧ X 2 1 = 0 := by
    have h1 : e₁A * X * e₂A = 0 := congrArg Subtype.val (h12 XT)
    have h2 : e₂A * X * e₁A = 0 := congrArg Subtype.val (h21 XT)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [he₁_e, he₂_e, Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun M : A => M 0 2) h1
    · simpa [he₁_e, he₂_e, Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun M : A => M 1 2) h1
    · simpa [he₁_e, he₂_e, Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun M : A => M 2 0) h2
    · simpa [he₁_e, he₂_e, Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun M : A => M 2 1) h2
  have hc22 : ∃ c : k, X 2 2 = algebraMap k L c := by
    obtain ⟨a, b, hab⟩ := L_basis_eq (X 2 2)
    by_cases hb : b = 0
    · exact ⟨a, by rw [hab, hb, zero_smul, add_zero, Algebra.smul_def, mul_one]⟩
    · exfalso
      have hse₂_mem : s • e₂A ∈ T := by
        have hval : (b⁻¹ • (e₂ * XT * e₂ - a • e₂)).1 = s • e₂A := by
          ext p q
          change (b⁻¹ • (e₂A * X * e₂A - a • e₂A)) p q = (s • e₂A) p q
          fin_cases p <;> fin_cases q <;>
            simp [he₂_e, Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply]
          rw [hab, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hb, one_smul]
        rw [← hval]
        exact (b⁻¹ • (e₂ * XT * e₂ - a • e₂)).2
      let se₂ : T := ⟨s • e₂A, hse₂_mem⟩
      have hse₂_comm : ∀ z : T, se₂ * z = z * se₂ := by
        intro z
        have h1 : e₁A * z.1 * e₂A = 0 := congrArg Subtype.val (h12 z)
        have h2 : e₂A * z.1 * e₁A = 0 := congrArg Subtype.val (h21 z)
        have hz02 : z.1 0 2 = 0 := by simpa [he₁_e, he₂_e, Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun Q : A => Q 0 2) h1
        have hz12 : z.1 1 2 = 0 := by simpa [he₁_e, he₂_e, Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun Q : A => Q 1 2) h1
        have hz20 : z.1 2 0 = 0 := by simpa [he₁_e, he₂_e, Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun Q : A => Q 2 0) h2
        have hz21 : z.1 2 1 = 0 := by simpa [he₁_e, he₂_e, Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun Q : A => Q 2 1) h2
        ext p q
        change ((s • e₂A) * z.1) p q = (z.1 * (s • e₂A)) p q
        fin_cases p <;> fin_cases q <;>
          simp [he₂_e, Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply,
            hz02, hz12, hz20, hz21, mul_comm]
      have hse₂_sq : se₂ * se₂ = t • e₂ := by
        ext p q
        change ((s • e₂A) * (s • e₂A)) p q = (t • e₂A) p q
        fin_cases p <;> fin_cases q <;>
          simp [he₂_e, Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply]
        rw [← sq, s_sq, Algebra.smul_def, mul_one]
      have hex : e₂ * se₂ = se₂ := by
        ext p q
        change (e₂A * (s • e₂A)) p q = (s • e₂A) p q
        fin_cases p <;> fin_cases q <;>
          simp [he₂_e, Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply]
      have hxe : se₂ * e₂ = se₂ := by rw [hse₂_comm e₂, hex]
      exact L_not_in_sep_subalgebra T hT se₂ e₂ hse₂_comm he₂_comm he₂_sqT hex hxe hse₂_sq
        2 2 (by change coeff₁ (e₂A 2 2) = 0; simp [he₂_e, coeff₁_one])
        (by change ¬coeff₁ ((s • e₂A) 2 2) = 0; simp [he₂_e, Matrix.smul_apply, coeff₁_s])
  let M : M2L := fun i j => X i.castSucc j.castSucc
  have hM_D : M ∈ D_ring := by
    by_contra hMD
    let φ : (D_ring × D_ring) →ₗ[k] M2L :=
      { toFun := fun p => p.1.1 + p.2.1 * M
        map_add' := fun p q => by simp [add_mul]; abel
        map_smul' := fun c p => by simp [smul_add, smul_mul_assoc] }
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨d₁, d₂⟩ hd
      by_cases hd₂ : d₂ = 0
      · subst hd₂
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero, zero_mul, add_zero] at hd
        have hd₁ : d₁ = 0 := Subtype.ext hd
        subst hd₁; rfl
      · exfalso
        obtain ⟨d₂', hd₂', _⟩ := D_div d₂ hd₂
        have h1 : d₂'.1 * (φ (d₁, d₂)) = 0 := by rw [hd, mul_zero]
        dsimp [φ] at h1
        rw [mul_add, ← mul_assoc, show d₂'.1 * d₂.1 = 1 from congrArg Subtype.val hd₂', one_mul] at h1
        have hM_eq : M = -(d₂'.1 * d₁.1) := eq_neg_of_add_eq_zero_right h1
        apply hMD
        rw [hM_eq]
        exact D_ring.neg_mem (D_ring.mul_mem d₂'.2 d₁.2)
    have hfin_M2L : Module.finrank k M2L = 8 := by
      let eM : M2L ≃ₗ[k] (Fin 2 × Fin 2 → L) :=
        { toFun := fun M p => M p.1 p.2
          invFun := fun f i j => f (i, j)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [eM.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, finrank_L]
      rfl
    have hφ_fin : Module.finrank k (D_ring × D_ring) = Module.finrank k M2L := by
      rw [Module.finrank_prod, finrank_D, hfin_M2L]
    have hφ_surj : Function.Surjective φ :=
      surjective_of_inj_finrank_eq φ hφ_inj hφ_fin
    obtain ⟨⟨d₁, d₂⟩, hd⟩ := hφ_surj (s • (1 : M2L))
    have hse₁_mem : s • e₁A ∈ T := by
      let d₁A : T := ⟨blockDiag (d₁, 0), hST ⟨(d₁, 0), rfl⟩⟩
      let d₂A : T := ⟨blockDiag (d₂, 0), hST ⟨(d₂, 0), rfl⟩⟩
      have heq : (d₁A + d₂A * (e₁ * XT * e₁)).1 = s • e₁A := by
        ext p q
        change (blockDiag (d₁, 0) + blockDiag (d₂, 0) * (e₁A * X * e₁A)) p q = (s • e₁A) p q
        have hd_pq : ∀ a b : Fin 2,
            d₁.1 a b + (d₂.1 a 0 * X 0 b.castSucc + d₂.1 a 1 * X 1 b.castSucc) =
            (s • (1 : M2L)) a b := fun a b => by
          have h := congrArg (fun Q : M2L => Q a b) hd
          dsimp [φ] at h
          rw [Matrix.mul_apply, Fin.sum_univ_two] at h
          simpa [M, Matrix.smul_apply] using h
        fin_cases p <;> fin_cases q <;>
          simp [he₁_e, Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, Matrix.one_apply]
        · simpa using hd_pq 0 0
        · simpa using hd_pq 0 1
        · simpa using hd_pq 1 0
        · simpa using hd_pq 1 1
      rw [← heq]
      exact (d₁A + d₂A * (e₁ * XT * e₁)).2
    let se₁ : T := ⟨s • e₁A, hse₁_mem⟩
    have hse₁_comm : ∀ z : T, se₁ * z = z * se₁ := by
      intro z
      have h1 : e₁A * z.1 * e₂A = 0 := congrArg Subtype.val (h12 z)
      have h2 : e₂A * z.1 * e₁A = 0 := congrArg Subtype.val (h21 z)
      have hz02 : z.1 0 2 = 0 := by simpa [he₁_e, he₂_e, Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun Q : A => Q 0 2) h1
      have hz12 : z.1 1 2 = 0 := by simpa [he₁_e, he₂_e, Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun Q : A => Q 1 2) h1
      have hz20 : z.1 2 0 = 0 := by simpa [he₁_e, he₂_e, Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun Q : A => Q 2 0) h2
      have hz21 : z.1 2 1 = 0 := by simpa [he₁_e, he₂_e, Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun Q : A => Q 2 1) h2
      ext p q
      change ((s • e₁A) * z.1) p q = (z.1 * (s • e₁A)) p q
      fin_cases p <;> fin_cases q <;>
        simp [he₁_e, Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply,
          hz02, hz12, hz20, hz21, mul_comm]
    have hse₁_sq : se₁ * se₁ = t • e₁ := by
      ext p q
      change ((s • e₁A) * (s • e₁A)) p q = (t • e₁A) p q
      fin_cases p <;> fin_cases q <;>
        simp [he₁_e, Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply]
      · rw [← sq, s_sq, Algebra.smul_def, mul_one]
      · rw [← sq, s_sq, Algebra.smul_def, mul_one]
    have hex : e₁ * se₁ = se₁ := by
      ext p q
      change (e₁A * (s • e₁A)) p q = (s • e₁A) p q
      fin_cases p <;> fin_cases q <;>
        simp [he₁_e, Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply]
    have hxe : se₁ * e₁ = se₁ := by rw [hse₁_comm e₁, hex]
    exact L_not_in_sep_subalgebra T hT se₁ e₁ hse₁_comm he₁_comm he₁_sqT hex hxe hse₁_sq
      0 0 (by change coeff₁ (e₁A 0 0) = 0; simp [he₁_e, coeff₁_one])
      (by change ¬coeff₁ ((s • e₁A) 0 0) = 0; simp [he₁_e, Matrix.smul_apply, coeff₁_s])
  rcases hc22 with ⟨c22, hc22⟩
  refine ⟨(⟨M, hM_D⟩, c22), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, hc22, hX_off.1, hX_off.2.1, hX_off.2.2.1, hX_off.2.2.2]

lemma S₂_maximal : OMA.S_mo_309428.IsMaximalSeparable S₂ := by
  refine ⟨S₂_separable, ?_⟩
  intro T hST hT
  apply le_antisymm _ hST
  let e₁ : T := ⟨e₁A, hST ⟨(1, 0), rfl⟩⟩
  let e₂ : T := ⟨e₂A, hST ⟨(0, 1), rfl⟩⟩
  have he_sum : e₁A + e₂A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [he₁_e, he₂_e, Matrix.one_apply]
  have he₁_sq : e₁A * e₁A = e₁A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, he₁_e]
  have he₂_sq : e₂A * e₂A = e₂A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, he₂_e]
  have he₁₂ : e₁A * e₂A = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, he₁_e, he₂_e]
  have he₂₁ : e₂A * e₁A = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, he₁_e, he₂_e]
  have he_sumT : e₁ + e₂ = 1 := by ext i j; exact congrArg (fun X : A => X i j) he_sum
  have he₁_sqT : e₁ * e₁ = e₁ := by ext i j; exact congrArg (fun X : A => X i j) he₁_sq
  have he₂_sqT : e₂ * e₂ = e₂ := by ext i j; exact congrArg (fun X : A => X i j) he₂_sq
  have he₁₂T : e₁ * e₂ = 0 := by ext i j; exact congrArg (fun X : A => X i j) he₁₂
  have he₂₁T : e₂ * e₁ = 0 := by ext i j; exact congrArg (fun X : A => X i j) he₂₁
  have hT_ss : IsSemisimpleRing T := by
    have hsem := hT k
    exact RingEquiv.isSemisimpleRing (Algebra.TensorProduct.lid k T).toRingEquiv
  by_cases h12 : ∃ x : T, e₁ * x * e₂ ≠ 0
  · exfalso
    by_cases h21 : ∃ y : T, e₂ * y * e₁ ≠ 0
    · exact S₂_no_both_off_diag T hST hT h12 h21
    · push Not at h21
      rcases h12 with ⟨x, hx⟩
      have hz : e₁ * x * e₂ = 0 :=
        @peirce_off_diag_zero T inferInstance hT_ss e₁ e₂ he_sumT he₁_sqT he₂_sqT he₁₂T he₂₁T h21 x
      exact hx hz
  · push Not at h12
    by_cases h21 : ∃ y : T, e₂ * y * e₁ ≠ 0
    · exfalso
      rcases h21 with ⟨y, hy⟩
      have he_sumT' : e₂ + e₁ = 1 := by rw [add_comm]; exact he_sumT
      have hz : e₂ * y * e₁ = 0 :=
        @peirce_off_diag_zero T inferInstance hT_ss e₂ e₁ he_sumT' he₂_sqT he₁_sqT he₂₁T he₁₂T h12 y
      exact hy hz
    · push Not at h21
      obtain ⟨he₁_comm, he₂_comm⟩ := central_idempotent_of_peirce e₁ e₂
        he_sumT he₁_sqT he₂_sqT he₁₂T he₂₁T h12 h21
      exact S₂_le_of_off_diag_zero T hST hT he₁_sqT he₂_sqT he₁_comm he₂_comm h12 h21

end Counterexample

end OMA.P_mo_309428

open OMA.P_mo_309428 OMA.S_mo_309428 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309428.main) := by
  intro h
  haveI : FiniteDimensional k A := finiteDimensional_A
  have hdim := h k A S₁ S₂ S₁_maximal S₂_maximal
  rw [finrank_S₁, finrank_S₂] at hdim
  exact absurd hdim (by decide)

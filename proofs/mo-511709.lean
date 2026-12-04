import OMAStatements.S_mo_511709

-- Disproof of mo-511709 by maha2.
-- Counterexample: a maximal subfield K of AlgebraicClosure (ULift Q) containing Q(zeta_3, i)
-- and avoiding zeta_9. Every finite Galois extension of K has cyclic 3-group Galois group,
-- every finite extension is K(zeta_{3^(r+1)}), and L^x / tors(L^x) is divisible, yet K is
-- neither algebraically closed, real closed, nor algebraic over a finite field.

namespace MO511709Disproof

open Polynomial

noncomputable section

universe u

/-- Lifting the rationals to universe `u` (non-reducible to avoid `ULift` SMul diamonds). -/
def Q : Type u := ULift.{u} ℚ

instance : Field Q.{u} := inferInstanceAs (Field (ULift.{u} ℚ))

/-- Ring equivalence between `Q` and `ℚ`. -/
def eQ : Q.{u} ≃+* ℚ := ULift.ringEquiv

instance : CharZero Q.{u} := by
  refine ⟨fun a b h => ?_⟩
  have h' : (a : ℚ) = (b : ℚ) := by
    have := congrArg eQ h
    simpa using this
  exact Nat.cast_injective h'

/-- Algebraic closure of `Q` in universe `u`. -/
abbrev E : Type u := AlgebraicClosure Q.{u}

instance : CharZero E.{u} :=
  charZero_of_injective_algebraMap (algebraMap Q.{u} E.{u}).injective

/-- Helper: `Nat.card` of the top subgroup of a finite group equals `Fintype.card`. -/
private lemma nat_card_top_eq {G : Type*} [Group G] [Fintype G] :
    Nat.card (⊤ : Subgroup G) = Fintype.card G := by
  rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]

/-! ### Part 1: Pure finite group and number-theoretic helper lemmas -/

/-- Lifting the exponent for `p = 3`: if `a ≡ 1 (mod 3^k)` and `a ≢ 1 (mod 3^(k+1))`
with `k ≥ 1`, then `a^3 ≡ 1 (mod 3^(k+1))` and `a^3 ≢ 1 (mod 3^(k+2))`. -/
private lemma lte_three_step {k a : ℕ} (hk : 1 ≤ k)
    (h1 : 3 ^ k ∣ a - 1) (h2 : ¬ 3 ^ (k + 1) ∣ a - 1) (ha : 1 ≤ a) :
    3 ^ (k + 1) ∣ a ^ 3 - 1 ∧ ¬ 3 ^ (k + 2) ∣ a ^ 3 - 1 := by
  obtain ⟨m, hm⟩ := h1
  have ha_eq : a = 1 + 3 ^ k * m := by omega
  have hm3 : ¬ 3 ∣ m := by
    intro h3
    obtain ⟨t, rfl⟩ := h3
    apply h2
    refine ⟨t, ?_⟩
    rw [hm, pow_succ]
    ring
  have hexp : a ^ 3 - 1 = 3 ^ (k + 1) * (m + 3 ^ k * m ^ 2 + 3 ^ (2 * k - 1) * m ^ 3) := by
    have hk1 : 1 ≤ 2 * k := by omega
    have hpow : 3 ^ (k + 1) * 3 ^ (2 * k - 1) = (3 ^ k) ^ 3 := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    have hpow2 : 3 ^ (k + 1) * 3 ^ k = 3 * (3 ^ k) ^ 2 := by
      rw [pow_succ, pow_two]
      ring
    have hsub : 1 ≤ a ^ 3 := one_le_pow₀ ha
    zify [hsub]
    rw [ha_eq]
    push_cast
    have hpow' : ((3 : ℤ) ^ (k + 1)) * (3 ^ (2 * k - 1)) = ((3 : ℤ) ^ k) ^ 3 := by
      exact_mod_cast hpow
    have hpow2' : ((3 : ℤ) ^ (k + 1)) * (3 ^ k) = 3 * ((3 : ℤ) ^ k) ^ 2 := by
      exact_mod_cast hpow2
    have h1' : (1 + (3 : ℤ) ^ k * m) ^ 3 - 1 =
        3 * (3 ^ k) * m + 3 * ((3 : ℤ) ^ k) ^ 2 * m ^ 2 + ((3 : ℤ) ^ k) ^ 3 * m ^ 3 := by ring
    rw [h1', ← hpow2', ← hpow', pow_succ]
    ring
  constructor
  · exact ⟨_, hexp⟩
  · intro hdvd
    rw [hexp, show k + 2 = (k + 1) + 1 by omega, pow_succ] at hdvd
    have hpos : 0 < 3 ^ (k + 1) := by positivity
    have h3 : 3 ∣ m + 3 ^ k * m ^ 2 + 3 ^ (2 * k - 1) * m ^ 3 :=
      (mul_dvd_mul_iff_left hpos.ne').mp hdvd
    have hd1 : 3 ∣ 3 ^ k * m ^ 2 :=
      dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
    have hd2 : 3 ∣ 3 ^ (2 * k - 1) * m ^ 3 :=
      dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
    have h12 : 3 ∣ 3 ^ k * m ^ 2 + 3 ^ (2 * k - 1) * m ^ 3 := dvd_add hd1 hd2
    have : 3 ∣ m := (Nat.dvd_add_left h12).mp (by rwa [add_assoc] at h3)
    exact hm3 this

/-- Iterated LTE: if `3 ∣ a - 1` and `¬ 9 ∣ a - 1`, then `¬ 3^(r+2) ∣ a^(3^r) - 1`. -/
private lemma lte_three_pow (r a : ℕ) (ha : 1 ≤ a) (h3 : 3 ∣ a - 1) (h9 : ¬ 9 ∣ a - 1) :
    3 ^ (r + 1) ∣ a ^ (3 ^ r) - 1 ∧ ¬ 3 ^ (r + 2) ∣ a ^ (3 ^ r) - 1 := by
  induction r with
  | zero =>
    simpa using And.intro h3 h9
  | succ r ih =>
    have hpow : a ^ (3 ^ (r + 1)) = (a ^ (3 ^ r)) ^ 3 := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    exact lte_three_step (by omega) ih.1 ih.2 (one_le_pow₀ ha)

/-- A finite group having a proper subgroup `H₀` of index 3 containing every proper subgroup
is cyclic of 3-power order. -/
private lemma cyclic_and_card_pow_three {G : Type*} [Group G] [Fintype G]
    (H₀ : Subgroup G) (hidx : Fintype.card G = 3 * Nat.card H₀)
    (hmax : ∀ H : Subgroup G, H ≠ ⊤ → H ≤ H₀) :
    (∃ g : G, ∀ x : G, x ∈ Subgroup.zpowers g) ∧ ∃ r : ℕ, Fintype.card G = 3 ^ r := by
  classical
  have hH₀_ne : H₀ ≠ ⊤ := by
    intro htop
    have hc : Nat.card H₀ = Fintype.card G := by
      rw [htop, nat_card_top_eq]
    have hpos : 0 < Fintype.card G := Fintype.card_pos
    omega
  have hex : ∃ g : G, g ∉ H₀ := by
    by_contra h
    push Not at h
    apply hH₀_ne
    ext x
    simp [h x]
  obtain ⟨g, hg⟩ := hex
  have hgen : Subgroup.zpowers g = ⊤ := by
    by_contra hne
    exact hg (hmax _ hne (Subgroup.mem_zpowers g))
  have hgen' : ∀ x : G, x ∈ Subgroup.zpowers g := fun x => by rw [hgen]; trivial
  have hord : orderOf g = Fintype.card G := by
    rw [← Nat.card_zpowers, hgen, nat_card_top_eq]
  refine ⟨⟨g, hgen'⟩, ?_⟩
  -- Every prime dividing |G| must equal 3.
  suffices hall : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → p = 3 by
    have hpos : 0 < Fintype.card G := Fintype.card_pos
    have hpf : (Fintype.card G).primeFactors ⊆ {3} := by
      intro p hp
      rw [Finset.mem_singleton]
      exact hall p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    have hprod := Nat.prod_primeFactors_pow_factorization hpos.ne'
    by_cases h3 : 3 ∈ (Fintype.card G).primeFactors
    · have hset : (Fintype.card G).primeFactors = {3} :=
        Finset.Subset.antisymm hpf (Finset.singleton_subset_iff.mpr h3)
      refine ⟨(Fintype.card G).factorization 3, ?_⟩
      calc Fintype.card G
          = ∏ p ∈ (Fintype.card G).primeFactors, p ^ (Fintype.card G).factorization p := hprod
        _ = 3 ^ (Fintype.card G).factorization 3 := by rw [hset, Finset.prod_singleton]
    · have hset : (Fintype.card G).primeFactors = ∅ := by
        ext p
        simp only [Finset.notMem_empty, iff_false]
        intro hp
        have := hpf hp
        rw [Finset.mem_singleton] at this
        exact h3 (this ▸ hp)
      refine ⟨0, ?_⟩
      calc Fintype.card G
          = ∏ p ∈ (Fintype.card G).primeFactors, p ^ (Fintype.card G).factorization p := hprod
        _ = 3 ^ 0 := by rw [hset, Finset.prod_empty, pow_zero]
  intro p hp hdvd
  by_contra hp3
  have hord_gp : orderOf (g ^ p) = Fintype.card G / p := by
    rw [orderOf_pow', hord, Nat.gcd_eq_right hdvd]
    exact hp.ne_zero
  have hcard_gp : Nat.card (Subgroup.zpowers (g ^ p)) = Fintype.card G / p := by
    rw [Nat.card_zpowers, hord_gp]
  have hlt : Fintype.card G / p < Fintype.card G :=
    Nat.div_lt_self Fintype.card_pos hp.one_lt
  have hne_top : Subgroup.zpowers (g ^ p) ≠ ⊤ := by
    intro htop
    have : Nat.card (Subgroup.zpowers (g ^ p)) = Fintype.card G := by
      rw [htop, nat_card_top_eq]
    omega
  have hle : Subgroup.zpowers (g ^ p) ≤ H₀ := hmax _ hne_top
  have hdvd_H₀ : Nat.card (Subgroup.zpowers (g ^ p)) ∣ Nat.card H₀ :=
    Subgroup.card_dvd_of_le hle
  rw [hcard_gp] at hdvd_H₀
  obtain ⟨t, ht⟩ := hdvd_H₀
  have hmul : Fintype.card G / p * p = Fintype.card G := Nat.div_mul_cancel hdvd
  have h3p : 3 * (Fintype.card G / p * t) = Fintype.card G / p * p := by
    rw [← ht, ← hidx, hmul]
  have hdiv_pos : 0 < Fintype.card G / p := Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hdvd) hp.pos
  have hp_eq : p = 3 * t := by
    have : Fintype.card G / p * p = Fintype.card G / p * (3 * t) := by linarith
    exact mul_left_cancel₀ hdiv_pos.ne' this
  have h3_dvd_p : 3 ∣ p := ⟨t, hp_eq⟩
  rcases (Nat.dvd_prime hp).mp h3_dvd_p with h1 | h3
  · omega
  · exact hp3 h3.symm

/-- In a finite cyclic group, two subgroups of the same cardinality are equal. -/
private lemma subgroup_eq_of_card_eq_of_cyclic {G : Type*} [Group G] [Fintype G]
    (g : G) (hgen : ∀ x : G, x ∈ Subgroup.zpowers g)
    {H₁ H₂ : Subgroup G} (hcard : Nat.card H₁ = Nat.card H₂) :
    H₁ = H₂ := by
  classical
  have hord : orderOf g = Fintype.card G := by
    have htop : Subgroup.zpowers g = ⊤ := by ext x; simp [hgen x]
    rw [← Nat.card_zpowers, htop, nat_card_top_eq]
  have key : ∀ H : Subgroup G, H = Subgroup.zpowers (g ^ (Fintype.card G / Nat.card H)) := by
    intro H
    set n := Nat.card H
    have hn_pos : 0 < n := Nat.card_pos
    have hn_dvd : n ∣ Fintype.card G := by
      have := Subgroup.card_subgroup_dvd_card H
      rwa [Nat.card_eq_fintype_card (α := G)] at this
    set d := Fintype.card G / n
    have hdn : d * n = Fintype.card G := Nat.div_mul_cancel hn_dvd
    have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hn_dvd) hn_pos
    have hle : H ≤ Subgroup.zpowers (g ^ d) := by
      intro x hx
      obtain ⟨k, rfl⟩ := hgen x
      have hx_pow : (g ^ k) ^ n = 1 := by
        have h1 : (⟨g ^ k, hx⟩ : H) ^ Fintype.card H = 1 := pow_card_eq_one
        have hcardH : n = Fintype.card H := Nat.card_eq_fintype_card
        rw [← hcardH] at h1
        have h2 := congrArg Subtype.val h1
        simpa using h2
      rw [← zpow_natCast, ← zpow_mul] at hx_pow
      have hdvd_z : (orderOf g : ℤ) ∣ k * (n : ℤ) := orderOf_dvd_iff_zpow_eq_one.mpr hx_pow
      rw [hord, ← hdn] at hdvd_z
      push_cast at hdvd_z
      have hd_dvd_k : (d : ℤ) ∣ k := by
        obtain ⟨m, hm⟩ := hdvd_z
        refine ⟨m, ?_⟩
        have : k * (n : ℤ) = (d : ℤ) * m * (n : ℤ) := by linarith
        exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne') this
      obtain ⟨m, rfl⟩ := hd_dvd_k
      refine ⟨m, ?_⟩
      show (g ^ d) ^ m = g ^ ((d : ℤ) * m)
      rw [← zpow_natCast, ← zpow_mul]
    have hcard_z : Nat.card (Subgroup.zpowers (g ^ d)) = n := by
      rw [Nat.card_zpowers, orderOf_pow' g hd_pos.ne', hord]
      have hd_dvd : d ∣ Fintype.card G := ⟨n, hdn.symm⟩
      rw [Nat.gcd_eq_right hd_dvd, ← hdn, Nat.mul_div_cancel_left n hd_pos]
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_z])
  rw [key H₁, key H₂, hcard]

/-! ### Part 2: Roots of unity `ζ r` and the Zorn-maximal base field `K` -/

/-- A fixed primitive 9th root of unity in `E` (root of `cyclotomic 9 Q`). -/
private def zeta9 : E.{u} := by
  have hdeg : (Polynomial.cyclotomic 9 Q.{u}).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic]
    have : Nat.totient 9 = 6 := by decide
    rw [this]
    decide
  have hdeg' : (Polynomial.map (algebraMap Q.{u} E.{u}) (Polynomial.cyclotomic 9 Q.{u})).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap Q.{u} E.{u}).injective]
    exact hdeg
  exact (IsAlgClosed.exists_root _ hdeg').choose

private lemma aeval_cyclotomic9_zeta9 :
    aeval zeta9.{u} (Polynomial.cyclotomic 9 Q.{u}) = 0 := by
  have hdeg : (Polynomial.cyclotomic 9 Q.{u}).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic]
    have : Nat.totient 9 = 6 := by decide
    rw [this]
    decide
  have hdeg' : (Polynomial.map (algebraMap Q.{u} E.{u}) (Polynomial.cyclotomic 9 Q.{u})).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap Q.{u} E.{u}).injective]
    exact hdeg
  have hroot := (IsAlgClosed.exists_root _ hdeg').choose_spec
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  exact hroot

private lemma cyclotomic9_eq :
    Polynomial.cyclotomic 9 Q.{u} = X ^ 6 + X ^ 3 + 1 := by
  have hrat : Polynomial.cyclotomic 9 ℚ = X ^ 6 + X ^ 3 + 1 := by
    have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 9) ℚ
    have hdiv : Nat.divisors 9 = {1, 3, 9} := by decide
    rw [hdiv] at hprod
    have h1 : Polynomial.cyclotomic 1 ℚ = X - 1 := Polynomial.cyclotomic_one ℚ
    have h3 : Polynomial.cyclotomic 3 ℚ = X ^ 2 + X + 1 := by
      rw [Polynomial.cyclotomic_prime, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      ring
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      OfNat.one_ne_ofNat, not_false_eq_true, or_self, show (3 : ℕ) ≠ 9 by decide] at hprod
    rw [h1, h3] at hprod
    have hfac : (X - 1 : ℚ[X]) * ((X ^ 2 + X + 1) * (X ^ 6 + X ^ 3 + 1)) = X ^ 9 - 1 := by ring
    have hne1 : (X - 1 : ℚ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
    have hne3 : (X ^ 2 + X + 1 : ℚ[X]) ≠ 0 := by
      intro h0
      have := congrArg (fun p => p.coeff 2) h0
      simp [Polynomial.coeff_X, Polynomial.coeff_one] at this
    exact mul_left_cancel₀ hne3 (mul_left_cancel₀ hne1 (hprod.trans hfac.symm))
  have hmap := Polynomial.map_cyclotomic 9 (eQ.{u}.symm : ℚ →+* Q.{u})
  rw [hrat] at hmap
  simpa using hmap.symm

private lemma cyclotomic9_irreducible : Irreducible (Polynomial.cyclotomic 9 Q.{u}) := by
  have hirr : Irreducible (Polynomial.cyclotomic 9 ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by decide)
  have hmap := Polynomial.map_cyclotomic 9 (eQ.{u}.symm : ℚ →+* Q.{u})
  rw [← hmap]
  let e : ℚ[X] ≃+* Q.{u}[X] := Polynomial.mapEquiv eQ.{u}.symm
  change Irreducible (e (Polynomial.cyclotomic 9 ℚ))
  refine ⟨?_, ?_⟩
  · intro hu
    exact hirr.not_isUnit (by
      have := hu.map e.symm.toMonoidHom
      simpa using this)
  · intro a b hab
    have hab' : Polynomial.cyclotomic 9 ℚ = e.symm a * e.symm b := by
      have := congrArg e.symm hab
      simpa using this
    rcases hirr.isUnit_or_isUnit hab' with ha | hb
    · left
      have := ha.map e.toMonoidHom
      simpa using this
    · right
      have := hb.map e.toMonoidHom
      simpa using this

private lemma zeta9_pow_six : zeta9.{u} ^ 6 + zeta9.{u} ^ 3 + 1 = 0 := by
  have h := aeval_cyclotomic9_zeta9.{u}
  rw [cyclotomic9_eq] at h
  simpa using h

/-- `zeta3 = zeta9 ^ 3`, a primitive cube root of unity in `E`. -/
private def zeta3 : E.{u} := zeta9.{u} ^ 3

private lemma zeta3_sq_add : zeta3.{u} ^ 2 + zeta3.{u} + 1 = 0 := by
  have h := zeta9_pow_six.{u}
  unfold zeta3
  linear_combination h

private lemma zeta3_pow_three : zeta3.{u} ^ 3 = 1 := by
  have h := zeta3_sq_add.{u}
  linear_combination (zeta3.{u} - 1) * h

private lemma zeta3_ne_one : zeta3.{u} ≠ 1 := by
  intro h
  have h0 := zeta3_sq_add.{u}
  rw [h] at h0
  have h3 : ((3 : ℕ) : E.{u}) = 0 := by
    push_cast
    linear_combination h0
  exact absurd h3 (Nat.cast_ne_zero.mpr (by decide))

private lemma zeta9_pow_nine : zeta9.{u} ^ 9 = 1 := by
  calc zeta9.{u} ^ 9 = (zeta9.{u} ^ 3) ^ 3 := by ring
    _ = zeta3.{u} ^ 3 := rfl
    _ = 1 := zeta3_pow_three.{u}

/-- A fixed square root of `-1` in `E`. -/
private def imagI : E.{u} :=
  (IsAlgClosed.exists_pow_nat_eq (-1 : E.{u}) (by decide : 0 < 2)).choose

private lemma imagI_sq : imagI.{u} ^ 2 = -1 :=
  (IsAlgClosed.exists_pow_nat_eq (-1 : E.{u}) (by decide : 0 < 2)).choose_spec

/-- The base subfield `K₀ = Q(zeta3, i) ≤ E`. -/
private def K0 : IntermediateField Q.{u} E.{u} :=
  IntermediateField.adjoin Q.{u} ({zeta3.{u}, imagI.{u}} : Set E.{u})

private lemma zeta3_mem_K0 : zeta3.{u} ∈ K0.{u} :=
  IntermediateField.subset_adjoin Q.{u} _ (by simp)

private lemma imagI_mem_K0 : imagI.{u} ∈ K0.{u} :=
  IntermediateField.subset_adjoin Q.{u} _ (by simp)

/-- Adjoining an integral element `a : E` to a finite-dimensional intermediate field `F / R`
yields a finite-dimensional intermediate field `L / R` of degree `[F : R] * deg(minpoly F a)`. -/
private lemma restrictScalars_adjoin_finrank {R : Type u} [Field R] [Algebra R E.{u}]
    (F : IntermediateField R E.{u}) [FiniteDimensional R F]
    (a : E.{u}) (ha : IsIntegral F a) :
    FiniteDimensional R ((IntermediateField.adjoin F ({a} : Set E.{u})).restrictScalars R) ∧
      Module.finrank R ((IntermediateField.adjoin F ({a} : Set E.{u})).restrictScalars R) =
        Module.finrank R F * (minpoly F a).natDegree := by
  let L_F : IntermediateField F E.{u} := IntermediateField.adjoin F ({a} : Set E.{u})
  let L : IntermediateField R E.{u} := L_F.restrictScalars R
  have hFL : F ≤ L := fun x hx => L_F.algebraMap_mem ⟨x, hx⟩
  let F_L : IntermediateField R L :=
    { carrier := {x : L | (x : E.{u}) ∈ F}
      mul_mem' := fun hx hy => F.mul_mem hx hy
      one_mem' := F.one_mem
      add_mem' := fun hx hy => F.add_mem hx hy
      zero_mem' := F.zero_mem
      inv_mem' := fun _ hx => F.inv_mem hx
      algebraMap_mem' := fun c => F.algebraMap_mem c }
  let eF : F ≃+* F_L :=
    { toFun := fun x => ⟨⟨x.1, hFL x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let eF_alg : F ≃ₐ[R] F_L :=
    { toRingEquiv := eF
      commutes' := fun _ => rfl }
  have : FiniteDimensional F L_F := IntermediateField.adjoin.finiteDimensional ha
  let d : ℕ := Module.finrank F L_F
  let b : Module.Basis (Fin d) F L_F := Module.finBasis F L_F
  let e : L ≃ₗ[F_L] (Fin d → F_L) :=
    { toFun := fun y i => eF (b.equivFun ⟨y.1, y.2⟩ i)
      invFun := fun v =>
        let z := b.equivFun.symm (fun i => eF.symm (v i))
        ⟨z.1, z.2⟩
      left_inv := fun y => by
        apply Subtype.ext
        have h1 : (fun i => eF.symm (eF (b.equivFun ⟨y.1, y.2⟩ i))) = b.equivFun ⟨y.1, y.2⟩ := by
          funext i; exact eF.symm_apply_apply _
        change (b.equivFun.symm (fun i => eF.symm (eF (b.equivFun ⟨y.1, y.2⟩ i)))).1 = y.1
        rw [h1, b.equivFun.symm_apply_apply]
      right_inv := fun v => by
        funext i
        have h2 : b.equivFun (b.equivFun.symm (fun j => eF.symm (v j))) i = eF.symm (v i) :=
          congrFun (b.equivFun.apply_symm_apply _) i
        change eF (b.equivFun (b.equivFun.symm (fun j => eF.symm (v j))) i) = v i
        rw [h2, eF.apply_symm_apply]
      map_add' := fun y₁ y₂ => by
        funext i
        have hadd : (⟨(y₁ + y₂ : L).1, (y₁ + y₂ : L).2⟩ : L_F) = ⟨y₁.1, y₁.2⟩ + ⟨y₂.1, y₂.2⟩ := rfl
        change eF (b.equivFun ⟨(y₁ + y₂ : L).1, (y₁ + y₂ : L).2⟩ i) =
          eF (b.equivFun ⟨y₁.1, y₁.2⟩ i) + eF (b.equivFun ⟨y₂.1, y₂.2⟩ i)
        rw [hadd, map_add, Pi.add_apply, map_add]
      map_smul' := fun c y => by
        funext i
        have hsmul : (⟨(c • y : L).1, (c • y : L).2⟩ : L_F) = eF.symm c • ⟨y.1, y.2⟩ := rfl
        change eF (b.equivFun ⟨(c • y : L).1, (c • y : L).2⟩ i) =
          c * eF (b.equivFun ⟨y.1, y.2⟩ i)
        rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, eF.apply_symm_apply] }
  have : FiniteDimensional F_L L := Module.Finite.equiv e.symm
  have : FiniteDimensional R F_L := Module.Finite.equiv eF_alg.toLinearEquiv
  have hfin : FiniteDimensional R L := Module.Finite.trans F_L L
  refine ⟨hfin, ?_⟩
  have hfr : Module.finrank F_L L = d := by
    rw [e.finrank_eq, Module.finrank_fin_fun]
  have hmul : Module.finrank R F_L * Module.finrank F_L L = Module.finrank R L :=
    Module.finrank_mul_finrank R F_L L
  rw [← hmul, ← eF_alg.toLinearEquiv.finrank_eq, hfr]
  exact congrArg (Module.finrank R F * ·) (IntermediateField.adjoin.finrank ha)

private lemma zeta9_notMem_K0 : zeta9.{u} ∉ K0.{u} := by
  intro hmem
  -- Step 1: finrank Q (Q⟮zeta9⟯) = 6
  have hmin : minpoly Q.{u} zeta9.{u} = Polynomial.cyclotomic 9 Q.{u} :=
    (minpoly.eq_of_irreducible_of_monic cyclotomic9_irreducible aeval_cyclotomic9_zeta9
      (Polynomial.cyclotomic.monic 9 Q.{u})).symm
  have hdeg9 : (minpoly Q.{u} zeta9.{u}).natDegree = 6 := by
    rw [hmin, Polynomial.natDegree_cyclotomic]
    decide
  have hfr9 : Module.finrank Q.{u} (IntermediateField.adjoin Q.{u} ({zeta9.{u}} : Set E.{u})) = 6 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := Q.{u}) zeta9.{u}), hdeg9]
  -- Step 2: finrank Q K0 ≤ 4
  let L1 : IntermediateField Q.{u} E.{u} := IntermediateField.adjoin Q.{u} ({zeta3.{u}} : Set E.{u})
  have hfr1 : Module.finrank Q.{u} L1 ≤ 2 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := Q.{u}) zeta3.{u})]
    have hle : (minpoly Q.{u} zeta3.{u}).natDegree ≤ (X ^ 2 + X + 1 : Q.{u}[X]).natDegree := by
      apply Polynomial.natDegree_le_of_dvd
      · exact minpoly.dvd Q.{u} zeta3.{u} (by simpa using zeta3_sq_add.{u})
      · intro h0
        have := congrArg (fun p => p.coeff 2) h0
        simp [Polynomial.coeff_X, Polynomial.coeff_one] at this
    have hdeg2 : (X ^ 2 + X + 1 : Q.{u}[X]).natDegree = 2 := by compute_degree!
    omega
  let L2 : IntermediateField L1 E.{u} := IntermediateField.adjoin L1 ({imagI.{u}} : Set E.{u})
  have hK0_eq : K0.{u} = L2.restrictScalars Q.{u} := by
    apply le_antisymm
    · rw [K0, IntermediateField.adjoin_le_iff]
      intro x hx
      rcases hx with rfl | rfl
      · exact L2.algebraMap_mem ⟨zeta3.{u}, IntermediateField.subset_adjoin _ _ (by simp)⟩
      · exact IntermediateField.subset_adjoin L1 _ (by simp)
    · intro x hx
      change x ∈ L2 at hx
      have hL1K0 : L1 ≤ K0.{u} := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        simp only [Set.mem_singleton_iff] at hy
        rw [hy]
        exact zeta3_mem_K0.{u}
      have hsub : L2 ≤ IntermediateField.extendScalars hL1K0 := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        simp only [Set.mem_singleton_iff] at hy
        rw [hy]
        exact imagI_mem_K0.{u}
      exact hsub hx
  have hdeg_i : (minpoly L1 imagI.{u}).natDegree ≤ 2 := by
    have hle : (minpoly L1 imagI.{u}).natDegree ≤ (X ^ 2 + 1 : L1[X]).natDegree := by
      apply Polynomial.natDegree_le_of_dvd
      · refine minpoly.dvd L1 imagI.{u} ?_
        simp [imagI_sq.{u}]
      · intro h0
        have := congrArg (fun p => p.coeff 2) h0
        simp [Polynomial.coeff_one] at this
    have hdeg2 : (X ^ 2 + 1 : L1[X]).natDegree = 2 := by compute_degree!
    omega
  have : FiniteDimensional Q.{u} L1 :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := Q.{u}) zeta3.{u})
  obtain ⟨hfin_L2, hfr_L2⟩ := restrictScalars_adjoin_finrank.{u} L1 imagI.{u}
    (Algebra.IsIntegral.isIntegral (R := L1) imagI.{u})
  have : FiniteDimensional Q.{u} K0.{u} := by
    rw [hK0_eq]
    exact hfin_L2
  have hfrK0 : Module.finrank Q.{u} K0.{u} ≤ 4 := by
    have hsame : Module.finrank Q.{u} K0.{u} = Module.finrank Q.{u} (L2.restrictScalars Q.{u}) :=
      (IntermediateField.equivOfEq hK0_eq).toLinearEquiv.finrank_eq
    rw [hsame, hfr_L2]
    exact Nat.mul_le_mul hfr1 hdeg_i
  -- Step 3: Q⟮zeta9⟯ ≤ K0 gives 6 ≤ 4, contradiction!
  have hle_field : IntermediateField.adjoin Q.{u} ({zeta9.{u}} : Set E.{u}) ≤ K0.{u} := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    rwa [hx]
  have hle_fr : Module.finrank Q.{u} (IntermediateField.adjoin Q.{u} ({zeta9.{u}} : Set E.{u})) ≤
      Module.finrank Q.{u} K0.{u} :=
    Submodule.finrank_mono (show (IntermediateField.adjoin Q.{u} ({zeta9.{u}} : Set E.{u})).toSubmodule ≤
      K0.{u}.toSubmodule from hle_field)
  omega

/-- Zorn's Lemma: existence of a maximal subfield `K` of `E` containing `K0` and avoiding `zeta9`. -/
private lemma exists_maximal_avoiding_zeta9 :
    ∃ K : IntermediateField Q.{u} E.{u},
      K0.{u} ≤ K ∧ zeta9.{u} ∉ K ∧
      ∀ F : IntermediateField Q.{u} E.{u}, K ≤ F → F ≠ K → zeta9.{u} ∈ F := by
  let S : Set (IntermediateField Q.{u} E.{u}) := {F | K0.{u} ≤ F ∧ zeta9.{u} ∉ F}
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∃ ub ∈ S, ∀ F ∈ c, F ≤ ub := by
    intro c hc hch
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨K0.{u}, ⟨le_rfl, zeta9_notMem_K0.{u}⟩, by simp⟩
    · refine ⟨sSup c, ⟨?_, ?_⟩, fun F hF => le_sSup hF⟩
      · obtain ⟨F₀, hF₀⟩ := hne
        exact (hc hF₀).1.trans (le_sSup hF₀)
      · intro hmem
        have hdir : DirectedOn (· ≤ ·) c := hch.directedOn
        have hmem_iSup : zeta9.{u} ∈ ⨆ F : c, (F : IntermediateField Q.{u} E.{u}) := by
          rwa [← sSup_eq_iSup']
        have : Nonempty c := hne.to_subtype
        have hdir' : Directed (· ≤ ·) (fun F : c => (F : IntermediateField Q.{u} E.{u})) := by
          intro a b
          obtain ⟨d, hd, ha, hb⟩ := hdir a.1 a.2 b.1 b.2
          exact ⟨⟨d, hd⟩, ha, hb⟩
        rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hdir', Set.mem_iUnion] at hmem_iSup
        obtain ⟨⟨F, hF⟩, hmemF⟩ := hmem_iSup
        exact (hc hF).2 hmemF
  obtain ⟨K, hKS, hmax⟩ := zorn_le₀ S hchain
  refine ⟨K, hKS.1, hKS.2, ?_⟩
  intro F hKF hne
  by_contra hnot
  have hFS : F ∈ S := ⟨hKS.1.trans hKF, hnot⟩
  exact hne (le_antisymm (hmax hFS hKF) hKF)

/-- The fixed counterexample field `K` (as an intermediate field `Q ≤ K ≤ E`). -/
private def K_if : IntermediateField Q.{u} E.{u} :=
  exists_maximal_avoiding_zeta9.{u}.choose

private lemma K0_le_K : K0.{u} ≤ K_if.{u} :=
  exists_maximal_avoiding_zeta9.{u}.choose_spec.1

private lemma zeta9_notMem_K : zeta9.{u} ∉ K_if.{u} :=
  exists_maximal_avoiding_zeta9.{u}.choose_spec.2.1

private lemma K_maximal {F : IntermediateField Q.{u} E.{u}} (hKF : K_if.{u} ≤ F) (hne : F ≠ K_if.{u}) :
    zeta9.{u} ∈ F :=
  exists_maximal_avoiding_zeta9.{u}.choose_spec.2.2 F hKF hne

private lemma zeta3_mem_K : zeta3.{u} ∈ K_if.{u} := K0_le_K.{u} zeta3_mem_K0.{u}
private lemma imagI_mem_K : imagI.{u} ∈ K_if.{u} := K0_le_K.{u} imagI_mem_K0.{u}

/-- The carrier type `K : Type u` of our counterexample field (non-reducible so typeclass search
does not unfold `K` into a subtype of `E`). -/
def K : Type u := K_if.{u}

instance : Field K.{u} := inferInstanceAs (Field K_if.{u})
instance : Algebra Q.{u} K.{u} := inferInstanceAs (Algebra Q.{u} K_if.{u})
instance : Algebra K.{u} E.{u} := inferInstanceAs (Algebra K_if.{u} E.{u})
instance : IsScalarTower Q.{u} K.{u} E.{u} := inferInstanceAs (IsScalarTower Q.{u} K_if.{u} E.{u})
instance : Algebra.IsAlgebraic K.{u} E.{u} := inferInstanceAs (Algebra.IsAlgebraic K_if.{u} E.{u})
instance : Normal K.{u} E.{u} := ⟨fun _ => IsAlgClosed.splits _⟩
instance : CharZero K.{u} :=
  charZero_of_injective_algebraMap (algebraMap Q.{u} K.{u}).injective

private def mkK (x : E.{u}) (hx : x ∈ K_if.{u}) : K.{u} := (⟨x, hx⟩ : K_if.{u})

private lemma algebraMap_mkK (x : E.{u}) (hx : x ∈ K_if.{u}) :
    algebraMap K.{u} E.{u} (mkK.{u} x hx) = x := rfl

private lemma algebraMap_K_mem (c : K.{u}) : algebraMap K.{u} E.{u} c ∈ K_if.{u} :=
  (c : K_if.{u}).2

/-! ### Part 3: `K` is NOT in `ListedClass` -/

private lemma not_isAlgClosed_K : ¬ IsAlgClosed K.{u} := by
  intro hAC
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (mkK.{u} zeta3.{u} zeta3_mem_K.{u})
    (by decide : 0 < 3)
  have hrE : (algebraMap K.{u} E.{u} r) ^ 3 = zeta3.{u} := by
    have := congrArg (algebraMap K.{u} E.{u}) hr
    simpa [algebraMap_mkK] using this
  have hz9_ne : zeta9.{u} ≠ 0 := by
    intro h0
    have := zeta9_pow_nine.{u}
    rw [h0] at this
    simp at this
  let rE : E.{u} := algebraMap K.{u} E.{u} r
  have hrE_mem : rE ∈ K_if.{u} := algebraMap_K_mem.{u} r
  have hratio : (rE / zeta9.{u}) ^ 3 = 1 := by
    rw [div_pow, hrE]
    change zeta3.{u} / zeta3.{u} = 1
    exact div_self (by intro h0; have := zeta3_pow_three.{u}; rw [h0] at this; simp at this)
  have hfac : (rE / zeta9.{u} - 1) * (rE / zeta9.{u} - zeta3.{u}) *
      (rE / zeta9.{u} - zeta3.{u} ^ 2) = 0 := by
    have h3 := zeta3_pow_three.{u}
    have h2 := zeta3_sq_add.{u}
    linear_combination hratio - (rE / zeta9.{u}) ^ 2 * h2 + (rE / zeta9.{u}) * (zeta3.{u} * h2) - h3
  have hcases : rE / zeta9.{u} = 1 ∨ rE / zeta9.{u} = zeta3.{u} ∨
      rE / zeta9.{u} = zeta3.{u} ^ 2 := by
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; left; exact sub_eq_zero.mp h2
    · right; right; exact sub_eq_zero.mp h3
  apply zeta9_notMem_K.{u}
  rcases hcases with h1 | h2 | h3
  · have : zeta9.{u} = rE := by
      have := (div_eq_iff hz9_ne).mp h1
      simpa using this.symm
    rw [this]; exact hrE_mem
  · have hmul : rE = zeta3.{u} * zeta9.{u} := (div_eq_iff hz9_ne).mp h2
    have : zeta9.{u} = rE * zeta3.{u} ^ 2 := by
      rw [hmul]
      linear_combination - zeta9.{u} * zeta3_pow_three.{u}
    rw [this]
    exact K_if.{u}.mul_mem hrE_mem (pow_mem zeta3_mem_K.{u} 2)
  · have hmul : rE = zeta3.{u} ^ 2 * zeta9.{u} := (div_eq_iff hz9_ne).mp h3
    have : zeta9.{u} = rE * zeta3.{u} := by
      rw [hmul]
      linear_combination - zeta9.{u} * zeta3_pow_three.{u}
    rw [this]
    exact K_if.{u}.mul_mem hrE_mem zeta3_mem_K.{u}

private lemma not_isRealClosed_K : ¬ IsRealClosed K.{u} := by
  intro hRC
  have : IsRealClosed K.{u} := hRC
  have hsq : IsSumSq (-1 : K.{u}) := by
    have hi : mkK.{u} imagI.{u} imagI_mem_K.{u} * mkK.{u} imagI.{u} imagI_mem_K.{u} = -1 := by
      apply (algebraMap K.{u} E.{u}).injective
      rw [map_mul, map_neg, map_one, algebraMap_mkK, ← sq]
      exact imagI_sq.{u}
    rw [← hi]
    exact IsSumSq.mul_self _
  exact IsSemireal.not_isSumSq_neg_one K.{u} hsq

private lemma not_algebraicOverFiniteField_K :
    ¬ OMA.S_mo_511709.AlgebraicOverFiniteField K.{u} := by
  rintro ⟨F, hF, hFin, hAlg, _⟩
  let := hF
  have := hFin
  let := hAlg
  have hnotinj : ¬ Function.Injective (fun n : ℕ => (n : F)) := by
    intro hinj
    exact absurd (Finite.of_injective _ hinj) (Infinite.not_finite (α := ℕ))
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨a, b, hab, hne⟩ := hnotinj
  have hKeq : (a : K.{u}) = (b : K.{u}) := by
    have := congrArg (algebraMap F K.{u}) hab
    simpa using this
  exact hne (Nat.cast_injective hKeq)

private lemma not_listedClass_K : ¬ OMA.S_mo_511709.ListedClass K.{u} := by
  rintro (h1 | h2 | h3)
  · exact not_isAlgClosed_K.{u} h1
  · exact not_isRealClosed_K.{u} h2
  · exact not_algebraicOverFiniteField_K.{u} h3

/-! ### Part 4: Tower of 3-power roots of unity and Galois structure over `K` -/

/-- Compatible sequence of `3^(r+1)`-th roots of unity in `E`:
`zetaSeq 0 = zeta3`, `zetaSeq 1 = zeta9`, `(zetaSeq (r + 1))^3 = zetaSeq r`. -/
private def zetaSeq : ℕ → E.{u}
  | 0 => zeta3.{u}
  | 1 => zeta9.{u}
  | r + 2 => (IsAlgClosed.exists_pow_nat_eq (zetaSeq (r + 1)) (by decide : 0 < 3)).choose

private lemma zetaSeq_succ_pow (r : ℕ) : zetaSeq.{u} (r + 1) ^ 3 = zetaSeq.{u} r := by
  cases r with
  | zero => rfl
  | succ r =>
    exact (IsAlgClosed.exists_pow_nat_eq (zetaSeq.{u} (r + 1)) (by decide : 0 < 3)).choose_spec

private lemma zetaSeq_pow_three_pow (r : ℕ) : zetaSeq.{u} r ^ (3 ^ r) = zeta3.{u} := by
  induction r with
  | zero => simp [zetaSeq]
  | succ r ih =>
    rw [pow_succ', pow_mul, zetaSeq_succ_pow, ih]

private lemma zetaSeq_pow_three_pow_succ (r : ℕ) : zetaSeq.{u} r ^ (3 ^ (r + 1)) = 1 := by
  rw [pow_succ, pow_mul, zetaSeq_pow_three_pow, zeta3_pow_three]

private lemma zetaSeq_ne_zero (r : ℕ) : zetaSeq.{u} r ≠ 0 := by
  intro h0
  have h := zetaSeq_pow_three_pow_succ.{u} r
  rw [h0, zero_pow (by positivity)] at h
  exact zero_ne_one h

private lemma zetaSeq_pow_eq_one_iff (r m : ℕ) :
    zetaSeq.{u} r ^ m = 1 ↔ 3 ^ (r + 1) ∣ m := by
  constructor
  · intro hm
    by_contra hndvd
    set g := Nat.gcd m (3 ^ (r + 1))
    have hg_dvd : g ∣ 3 ^ (r + 1) := Nat.gcd_dvd_right m (3 ^ (r + 1))
    have hg_lt : g < 3 ^ (r + 1) := by
      have hle := Nat.le_of_dvd (by positivity) hg_dvd
      refine lt_of_le_of_ne hle ?_
      intro heq
      apply hndvd
      rw [← heq]
      exact Nat.gcd_dvd_left m (3 ^ (r + 1))
    -- Since g | 3^(r+1) and g < 3^(r+1), we have g | 3^r.
    have hg_dvd_r : g ∣ 3 ^ r := by
      rw [Nat.dvd_prime_pow (by decide : Nat.Prime 3)] at hg_dvd
      obtain ⟨j, hj, hgj⟩ := hg_dvd
      have hjr : j ≤ r := by
        by_contra h
        have hj_eq : j = r + 1 := by omega
        rw [hgj, hj_eq] at hg_lt
        exact lt_irrefl _ hg_lt
      rw [hgj]
      exact pow_dvd_pow 3 hjr
    -- Using Bezout on gcd, (zetaSeq r)^g = 1.
    have hbez : (g : ℤ) = (m : ℤ) * Nat.gcdA m (3 ^ (r + 1)) +
        ((3 ^ (r + 1) : ℕ) : ℤ) * Nat.gcdB m (3 ^ (r + 1)) := Nat.gcd_eq_gcd_ab m (3 ^ (r + 1))
    have hzg : zetaSeq.{u} r ^ g = 1 := by
      have hz1 : zetaSeq.{u} r ^ (g : ℤ) = 1 := by
        rw [hbez, zpow_add₀ (zetaSeq_ne_zero.{u} r), zpow_mul, zpow_mul,
          zpow_natCast, zpow_natCast, hm, zetaSeq_pow_three_pow_succ.{u} r]
        simp
      simpa using hz1
    obtain ⟨t, ht⟩ := hg_dvd_r
    have h3 : zeta3.{u} = 1 := by
      rw [← zetaSeq_pow_three_pow.{u} r, ht, pow_mul, hzg, one_pow]
    exact zeta3_ne_one.{u} h3
  · rintro ⟨t, rfl⟩
    rw [pow_mul, zetaSeq_pow_three_pow_succ.{u} r, one_pow]

/-- Every nontrivial intermediate field `F : IntermediateField K E` contains `zeta9`. -/
private lemma zeta9_mem_of_ne_bot {F : IntermediateField K.{u} E.{u}} (hF : F ≠ ⊥) :
    zeta9.{u} ∈ F := by
  let F' : IntermediateField Q.{u} E.{u} :=
    { carrier := F.carrier
      mul_mem' := F.mul_mem'
      one_mem' := F.one_mem'
      add_mem' := F.add_mem'
      zero_mem' := F.zero_mem'
      inv_mem' := F.inv_mem'
      algebraMap_mem' := fun q => by
        have h1 : algebraMap Q.{u} E.{u} q = algebraMap K.{u} E.{u} (algebraMap Q.{u} K.{u} q) := rfl
        rw [h1]
        exact F.algebraMap_mem (algebraMap Q.{u} K.{u} q) }
  have hle : K_if.{u} ≤ F' := fun x hx => F.algebraMap_mem (mkK.{u} x hx)
  have hne : F' ≠ K_if.{u} := by
    intro heq
    apply hF
    apply le_antisymm _ bot_le
    intro x hx
    have hx' : x ∈ K_if.{u} := heq ▸ (hx : x ∈ F')
    exact (⊥ : IntermediateField K.{u} E.{u}).algebraMap_mem (mkK.{u} x hx')
  exact K_maximal.{u} hle hne

/-- The intermediate field `K⟮zetaSeq r⟯ ≤ E`. -/
private def Kr (r : ℕ) : IntermediateField K.{u} E.{u} :=
  IntermediateField.adjoin K.{u} ({zetaSeq.{u} r} : Set E.{u})

private lemma zetaSeq_mem_Kr (r : ℕ) : zetaSeq.{u} r ∈ Kr.{u} r :=
  IntermediateField.subset_adjoin K.{u} _ (by simp)

private lemma Kr_le_succ (r : ℕ) : Kr.{u} r ≤ Kr.{u} (r + 1) := by
  rw [Kr, IntermediateField.adjoin_le_iff]
  intro x hx
  simp only [Set.mem_singleton_iff] at hx
  rw [hx, ← zetaSeq_succ_pow.{u} r]
  exact pow_mem (zetaSeq_mem_Kr.{u} (r + 1)) 3

private lemma Kr_mono {a b : ℕ} (hab : a ≤ b) : Kr.{u} a ≤ Kr.{u} b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Kr_le_succ.{u} _)

private lemma Kr_zero_eq_bot : Kr.{u} 0 = ⊥ := by
  apply le_antisymm _ bot_le
  rw [Kr, IntermediateField.adjoin_le_iff]
  intro x hx
  simp only [Set.mem_singleton_iff] at hx
  rw [hx]
  exact (⊥ : IntermediateField K.{u} E.{u}).algebraMap_mem (mkK.{u} zeta3.{u} zeta3_mem_K.{u})

private lemma finrank_Kr_le (r : ℕ) : Module.finrank K.{u} (Kr.{u} r) ≤ 3 ^ r := by
  have hint : IsIntegral K.{u} (zetaSeq.{u} r) := Algebra.IsIntegral.isIntegral (zetaSeq.{u} r)
  rw [Kr, IntermediateField.adjoin.finrank hint]
  have hroot : aeval (zetaSeq.{u} r)
      (X ^ (3 ^ r) - C (mkK.{u} zeta3.{u} zeta3_mem_K.{u})) = 0 := by
    simp [algebraMap_mkK, zetaSeq_pow_three_pow.{u} r]
  have hdvd := minpoly.dvd K.{u} (zetaSeq.{u} r) hroot
  have hne : (X ^ (3 ^ r) - C (mkK.{u} zeta3.{u} zeta3_mem_K.{u}) : K.{u}[X]) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p => p.coeff (3 ^ r)) h0
    simp [Polynomial.coeff_C] at h1
  have hle := Polynomial.natDegree_le_of_dvd hdvd hne
  have hdeg : (X ^ (3 ^ r) - C (mkK.{u} zeta3.{u} zeta3_mem_K.{u}) : K.{u}[X]).natDegree = 3 ^ r := by
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  omega

private lemma finiteDimensional_Kr (r : ℕ) : FiniteDimensional K.{u} (Kr.{u} r) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (zetaSeq.{u} r))

/-- Every finite Galois extension `M / K` inside `E` has cyclic 3-power Galois group. -/
private lemma galois_cyclic_and_card_pow_three (M : IntermediateField K.{u} E.{u})
    [FiniteDimensional K.{u} M] [IsGalois K.{u} M] :
    (∃ g : (M ≃ₐ[K.{u}] M), ∀ x : (M ≃ₐ[K.{u}] M), x ∈ Subgroup.zpowers g) ∧
    ∃ r : ℕ, Module.finrank K.{u} M = 3 ^ r := by
  classical
  by_cases hM : M = ⊥
  · have hfr : Module.finrank K.{u} M = 1 := by
      rw [hM]
      exact IntermediateField.finrank_bot
    have hcard : Fintype.card (M ≃ₐ[K.{u}] M) = 1 := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hfr]
    have : Subsingleton (M ≃ₐ[K.{u}] M) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    exact ⟨⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩, ⟨0, by simpa using hfr⟩⟩
  · have hz9M : zeta9.{u} ∈ M := zeta9_mem_of_ne_bot.{u} hM
    -- Define K1 ≤ M as K⟮zeta9⟯ inside M.
    let K1M : IntermediateField K.{u} M :=
      IntermediateField.adjoin K.{u} ({(⟨zeta9.{u}, hz9M⟩ : M)} : Set M)
    have hK1_fr : Module.finrank K.{u} K1M = 3 := by
      -- Every root of X^3 - zeta3 in E is not in K, so X^3 - zeta3 is irreducible of degree 3!
      have hirr : Irreducible (X ^ 3 - C (mkK.{u} zeta3.{u} zeta3_mem_K.{u}) : K.{u}[X]) := by
        have hdeg : (X ^ 3 - C (mkK.{u} zeta3.{u} zeta3_mem_K.{u}) : K.{u}[X]).natDegree = 3 := by
          rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
        have hne_p : (X ^ 3 - C (mkK.{u} zeta3.{u} zeta3_mem_K.{u}) : K.{u}[X]) ≠ 0 :=
          (Polynomial.monic_X_pow_sub_C _ (by decide)).ne_zero
        rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro r hr
        rw [Polynomial.mem_roots hne_p, Polynomial.IsRoot] at hr
        let rE : E.{u} := algebraMap K.{u} E.{u} r
        have hrE_mem : rE ∈ K_if.{u} := algebraMap_K_mem.{u} r
        have hrE : rE ^ 3 = zeta3.{u} := by
          have := congrArg (algebraMap K.{u} E.{u}) hr
          simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
            map_sub, map_pow, map_zero, algebraMap_mkK] at this
          exact sub_eq_zero.mp this
        have hz9_ne : zeta9.{u} ≠ 0 := zetaSeq_ne_zero.{u} 1
        have hratio : (rE / zeta9.{u}) ^ 3 = 1 := by
          rw [div_pow, hrE]
          exact div_self (zetaSeq_ne_zero.{u} 0)
        have hfac : (rE / zeta9.{u} - 1) * (rE / zeta9.{u} - zeta3.{u}) *
            (rE / zeta9.{u} - zeta3.{u} ^ 2) = 0 := by
          have h3 := zeta3_pow_three.{u}
          have h2 := zeta3_sq_add.{u}
          linear_combination hratio - (rE / zeta9.{u}) ^ 2 * h2 +
            (rE / zeta9.{u}) * (zeta3.{u} * h2) - h3
        apply zeta9_notMem_K.{u}
        rcases mul_eq_zero.mp hfac with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · have : zeta9.{u} = rE := by
              have := (div_eq_iff hz9_ne).mp (sub_eq_zero.mp h1)
              simpa using this.symm
            rw [this]; exact hrE_mem
          · have hmul := (div_eq_iff hz9_ne).mp (sub_eq_zero.mp h2)
            have : zeta9.{u} = rE * zeta3.{u} ^ 2 := by
              rw [hmul]; linear_combination - zeta9.{u} * zeta3_pow_three.{u}
            rw [this]; exact K_if.{u}.mul_mem hrE_mem (pow_mem zeta3_mem_K.{u} 2)
        · have hmul := (div_eq_iff hz9_ne).mp (sub_eq_zero.mp h3)
          have : zeta9.{u} = rE * zeta3.{u} := by
            rw [hmul]; linear_combination - zeta9.{u} * zeta3_pow_three.{u}
          rw [this]; exact K_if.{u}.mul_mem hrE_mem zeta3_mem_K.{u}
      have hmin_eq : minpoly K.{u} (⟨zeta9.{u}, hz9M⟩ : M) =
          X ^ 3 - C (mkK.{u} zeta3.{u} zeta3_mem_K.{u}) := by
        symm
        apply minpoly.eq_of_irreducible_of_monic hirr
        · apply Subtype.ext
          simp [zeta3, algebraMap_mkK]
        · exact Polynomial.monic_X_pow_sub_C _ (by decide)
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (⟨zeta9.{u}, hz9M⟩ : M)),
        hmin_eq, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
    let H₀ : Subgroup (M ≃ₐ[K.{u}] M) := K1M.fixingSubgroup
    have hidx : Fintype.card (M ≃ₐ[K.{u}] M) = 3 * Nat.card H₀ := by
      have hG : Fintype.card (M ≃ₐ[K.{u}] M) = Module.finrank K.{u} M := by
        rw [← Nat.card_eq_fintype_card]
        exact IsGalois.card_aut_eq_finrank K.{u} M
      have hH₀ : Nat.card H₀ = Module.finrank K1M M :=
        IsGalois.card_fixingSubgroup_eq_finrank K1M
      have hmul := Module.finrank_mul_finrank K.{u} K1M M
      rw [hG, hH₀, ← hmul, hK1_fr]
    have hmax : ∀ H : Subgroup (M ≃ₐ[K.{u}] M), H ≠ ⊤ → H ≤ H₀ := by
      intro H hHne
      have hfix_ne : IntermediateField.fixedField H ≠ ⊥ := by
        intro hbot
        apply hHne
        have := IntermediateField.fixingSubgroup_fixedField H
        rw [hbot] at this
        rw [← this]
        ext σ
        simp
      let F_E : IntermediateField K.{u} E.{u} :=
        (IntermediateField.fixedField H).map M.val
      have hFE_ne : F_E ≠ ⊥ := by
        intro hbot
        apply hfix_ne
        apply le_antisymm _ bot_le
        intro x hx
        have hxE : (x : E.{u}) ∈ F_E := ⟨x, hx, rfl⟩
        rw [hbot] at hxE
        obtain ⟨c, hc⟩ := hxE
        have hx_eq : x = algebraMap K.{u} M c := Subtype.ext hc.symm
        rw [hx_eq]
        exact (⊥ : IntermediateField K.{u} M).algebraMap_mem c
      have hz9_in : zeta9.{u} ∈ F_E := zeta9_mem_of_ne_bot.{u} hFE_ne
      obtain ⟨y, hy, hy_eq⟩ := hz9_in
      have hy_val : y = ⟨zeta9.{u}, hz9M⟩ := Subtype.ext hy_eq
      rw [hy_val] at hy
      have hK1_le : K1M ≤ IntermediateField.fixedField H := by
        rw [IntermediateField.adjoin_le_iff]
        intro z hz
        simp only [Set.mem_singleton_iff] at hz
        rwa [hz]
      rw [← IntermediateField.fixingSubgroup_fixedField H]
      exact IntermediateField.fixingSubgroup_antitone hK1_le
    obtain ⟨hcyc, r, hr⟩ := cyclic_and_card_pow_three H₀ hidx hmax
    refine ⟨hcyc, r, ?_⟩
    rw [← IsGalois.card_aut_eq_finrank K.{u} M, Nat.card_eq_fintype_card, hr]

/-- Roots of `X ^ (3 ^ (r + 1)) - 1` in `E` are precisely the powers of `zetaSeq r`. -/
private lemma eq_pow_zetaSeq_of_pow_eq_one (r : ℕ) {w : E.{u}}
    (hw : w ^ (3 ^ (r + 1)) = 1) :
    ∃ a : ℕ, 1 ≤ a ∧ w = zetaSeq.{u} r ^ a := by
  classical
  let n := 3 ^ (r + 1)
  let s : Finset E.{u} := (Finset.range n).image (fun k => zetaSeq.{u} r ^ k)
  have hinj : Set.InjOn (fun k => zetaSeq.{u} r ^ k) (Finset.range n : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    dsimp only at hab
    have hn : n = 3 ^ (r + 1) := rfl
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : zetaSeq.{u} r ^ (b - a) = 1 := by
        have hmul : zetaSeq.{u} r ^ a * zetaSeq.{u} r ^ (b - a) = zetaSeq.{u} r ^ a * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hlt.le, hab, mul_one]
        exact mul_left_cancel₀ (pow_ne_zero a (zetaSeq_ne_zero.{u} r)) hmul
      have hdvd := (zetaSeq_pow_eq_one_iff.{u} r (b - a)).mp hpow
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hpow : zetaSeq.{u} r ^ (a - b) = 1 := by
        have hmul : zetaSeq.{u} r ^ b * zetaSeq.{u} r ^ (a - b) = zetaSeq.{u} r ^ b * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hgt.le, ← hab, mul_one]
        exact mul_left_cancel₀ (pow_ne_zero b (zetaSeq_ne_zero.{u} r)) hmul
      have hdvd := (zetaSeq_pow_eq_one_iff.{u} r (a - b)).mp hpow
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  have hcard : s.card = n := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hprod_dvd : ∀ (t : Finset E.{u}) (f : E.{u}[X]),
      (∀ a ∈ t, f.IsRoot a) → (∏ a ∈ t, (X - C a)) ∣ f := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro f _; simp
    | insert a t hat ih =>
      intro f hf
      rw [Finset.prod_insert hat]
      have ha_dvd : (X - C a) ∣ f := Polynomial.dvd_iff_isRoot.mpr (hf a (Finset.mem_insert_self a t))
      obtain ⟨g, rfl⟩ := ha_dvd
      apply mul_dvd_mul_left
      apply ih
      intro b hb
      have hfb : ((X - C a) * g).IsRoot b := hf b (Finset.mem_insert_of_mem hb)
      rw [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hfb
      have hba : b - a ≠ 0 := sub_ne_zero.mpr (fun h => hat (h ▸ hb))
      exact (mul_eq_zero.mp hfb).resolve_left hba
  have hP_ne : (X ^ n - 1 : E.{u}[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff n) h0
    have hpos : 0 < n := by positivity
    simp [Polynomial.coeff_one, hpos.ne'] at this
  have hP_monic : (X ^ n - 1 : E.{u}[X]).Monic :=
    Polynomial.monic_X_pow_sub_C 1 (by positivity)
  have hdvd : (∏ a ∈ s, (X - C a)) ∣ (X ^ n - 1 : E.{u}[X]) := by
    apply hprod_dvd
    intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨k, _, rfl⟩ := ha
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, ← pow_mul, mul_comm, pow_mul, zetaSeq_pow_three_pow_succ.{u} r, one_pow,
      sub_self]
  have hprod_monic : (∏ a ∈ s, (X - C a) : E.{u}[X]).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)
  have hprod_deg : (∏ a ∈ s, (X - C a) : E.{u}[X]).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)]
    simp [hcard]
  have hP_deg : (X ^ n - 1 : E.{u}[X]).natDegree = n := by
    have hpos : 0 < n := by positivity
    rw [show (1 : E.{u}[X]) = C 1 from rfl, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  obtain ⟨q, hq⟩ := hdvd
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hP_ne hq
  have hq_deg : q.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul hprod_monic.ne_zero hq_ne, hprod_deg, hP_deg] at hdeg
    omega
  have hq_eq : q = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hq
    rw [hP_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul] at hlc
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
    have hc0 : q.coeff 0 = 1 := by
      rw [← hq_deg, ← Polynomial.leadingCoeff, ← hlc]
    rw [hc0, map_one]
  rw [hq_eq, mul_one] at hq
  have heval : (∏ a ∈ s, (X - C a)).eval w = 0 := by
    rw [← hq, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, hw,
      sub_self]
  rw [Polynomial.eval_prod] at heval
  rw [Finset.prod_eq_zero_iff] at heval
  obtain ⟨a, ha, hwa⟩ := heval
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hwa
  rw [Finset.mem_image] at ha
  obtain ⟨k, _, rfl⟩ := ha
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨n, Nat.one_le_pow _ 3 (by decide), ?_⟩
    rw [hwa, pow_zero, zetaSeq_pow_three_pow_succ.{u} r]
  · exact ⟨k, hk, hwa⟩

/-- `Kr r` is normal (hence Galois) over `K`. -/
private lemma normal_Kr (r : ℕ) : Normal K.{u} (Kr.{u} r) := by
  classical
  have : FiniteDimensional K.{u} (Kr.{u} r) := finiteDimensional_Kr.{u} r
  let n := 3 ^ (r + 1)
  let z : Kr.{u} r := ⟨zetaSeq.{u} r, zetaSeq_mem_Kr.{u} r⟩
  let P : K.{u}[X] := X ^ n - 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff n) h0
    have hpos : 0 < n := by positivity
    simp [P, Polynomial.coeff_one, hpos.ne'] at this
  have hz_pow : z ^ n = 1 := by
    apply Subtype.ext
    exact zetaSeq_pow_three_pow_succ.{u} r
  have hz_ne : z ≠ 0 := fun h => zetaSeq_ne_zero.{u} r (congrArg Subtype.val h)
  let s : Finset (Kr.{u} r) := (Finset.range n).image (fun k => z ^ k)
  have hinj : Set.InjOn (fun k => z ^ k) (Finset.range n : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have habE : zetaSeq.{u} r ^ a = zetaSeq.{u} r ^ b := congrArg Subtype.val hab
    have hn : n = 3 ^ (r + 1) := rfl
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : zetaSeq.{u} r ^ (b - a) = 1 := by
        have hmul : zetaSeq.{u} r ^ a * zetaSeq.{u} r ^ (b - a) = zetaSeq.{u} r ^ a * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hlt.le, habE, mul_one]
        exact mul_left_cancel₀ (pow_ne_zero a (zetaSeq_ne_zero.{u} r)) hmul
      have hdvd := (zetaSeq_pow_eq_one_iff.{u} r (b - a)).mp hpow
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hpow : zetaSeq.{u} r ^ (a - b) = 1 := by
        have hmul : zetaSeq.{u} r ^ b * zetaSeq.{u} r ^ (a - b) = zetaSeq.{u} r ^ b * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hgt.le, ← habE, mul_one]
        exact mul_left_cancel₀ (pow_ne_zero b (zetaSeq_ne_zero.{u} r)) hmul
      have hdvd := (zetaSeq_pow_eq_one_iff.{u} r (a - b)).mp hpow
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  have hcard : s.card = n := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hprod_dvd : ∀ (t : Finset (Kr.{u} r)) (f : (Kr.{u} r)[X]),
      (∀ a ∈ t, f.IsRoot a) → (∏ a ∈ t, (X - C a)) ∣ f := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro f _; simp
    | insert a t hat ih =>
      intro f hf
      rw [Finset.prod_insert hat]
      have ha_dvd : (X - C a) ∣ f := Polynomial.dvd_iff_isRoot.mpr (hf a (Finset.mem_insert_self a t))
      obtain ⟨g, rfl⟩ := ha_dvd
      apply mul_dvd_mul_left
      apply ih
      intro b hb
      have hfb : ((X - C a) * g).IsRoot b := hf b (Finset.mem_insert_of_mem hb)
      rw [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hfb
      have hba : b - a ≠ 0 := sub_ne_zero.mpr (fun h => hat (h ▸ hb))
      exact (mul_eq_zero.mp hfb).resolve_left hba
  have hPM_eq : Polynomial.map (algebraMap K.{u} (Kr.{u} r)) P = X ^ n - 1 := by
    simp [P]
  have hPM_ne : (X ^ n - 1 : (Kr.{u} r)[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff n) h0
    have hpos : 0 < n := by positivity
    simp [Polynomial.coeff_one, hpos.ne'] at this
  have hPM_monic : (X ^ n - 1 : (Kr.{u} r)[X]).Monic :=
    Polynomial.monic_X_pow_sub_C 1 (by positivity)
  have hdvd : (∏ a ∈ s, (X - C a)) ∣ (X ^ n - 1 : (Kr.{u} r)[X]) := by
    apply hprod_dvd
    intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨k, _, rfl⟩ := ha
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, ← pow_mul, mul_comm, pow_mul, hz_pow, one_pow, sub_self]
  have hprod_monic : (∏ a ∈ s, (X - C a) : (Kr.{u} r)[X]).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)
  have hprod_deg : (∏ a ∈ s, (X - C a) : (Kr.{u} r)[X]).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)]
    simp [hcard]
  have hPM_deg : (X ^ n - 1 : (Kr.{u} r)[X]).natDegree = n := by
    have hpos : 0 < n := by positivity
    rw [show (1 : (Kr.{u} r)[X]) = C 1 from rfl, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  obtain ⟨q, hq⟩ := hdvd
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact hPM_ne hq
  have hq_deg : q.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul hprod_monic.ne_zero hq_ne, hprod_deg, hPM_deg] at hdeg
    omega
  have hq_eq : q = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hq
    rw [hPM_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul] at hlc
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
    have hc0 : q.coeff 0 = 1 := by
      rw [← hq_deg, ← Polynomial.leadingCoeff, ← hlc]
    rw [hc0, map_one]
  rw [hq_eq, mul_one] at hq
  have hsplit : Polynomial.Splits (P.map (algebraMap K.{u} (Kr.{u} r))) := by
    rw [hPM_eq, hq]
    exact Polynomial.Splits.prod (fun a _ => Polynomial.Splits.X_sub_C a)
  have hadj : Algebra.adjoin K.{u} (P.rootSet (Kr.{u} r)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hz_root : z ∈ P.rootSet (Kr.{u} r) := by
      rw [Polynomial.mem_rootSet_of_ne hP_ne]
      simp [P, hz_pow]
    have hx_alg : (x : E.{u}) ∈ Algebra.adjoin K.{u} ({zetaSeq.{u} r} : Set E.{u}) := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic (R := K.{u}) (zetaSeq.{u} r))]
      exact x.2
    have hmap : (Algebra.adjoin K.{u} ({z} : Set (Kr.{u} r))).map (Kr.{u} r).val =
        Algebra.adjoin K.{u} ({zetaSeq.{u} r} : Set E.{u}) := by
      rw [AlgHom.map_adjoin, Set.image_singleton]
      rfl
    rw [← hmap] at hx_alg
    obtain ⟨y, hy, hyx⟩ := hx_alg
    have hy_eq : y = x := Subtype.ext hyx
    rw [← hy_eq]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hz_root) hy
  have : Polynomial.IsSplittingField K.{u} (Kr.{u} r) P :=
    ⟨hsplit, hadj⟩
  exact Normal.of_isSplittingField P

private lemma isGalois_Kr (r : ℕ) : IsGalois K.{u} (Kr.{u} r) :=
  { to_normal := normal_Kr.{u} r
    to_isSeparable := inferInstance }

private lemma zetaSeq_pow_three_pow_diff (r : ℕ) :
    zetaSeq.{u} (r + 1) ^ (3 ^ r) = zeta9.{u} := by
  induction r with
  | zero => simp [zetaSeq]
  | succ r ih =>
    rw [pow_succ', pow_mul, zetaSeq_succ_pow, ih]

/-- Helper: restrict `A ≤ B` (both intermediate fields of `E/K`) to an intermediate field of `B/K`. -/
private def subOfLe {A B : IntermediateField K.{u} E.{u}} (_hAB : A ≤ B) :
    IntermediateField K.{u} B where
  carrier := {x : B | (x : E.{u}) ∈ A}
  mul_mem' hx hy := A.mul_mem hx hy
  one_mem' := A.one_mem
  add_mem' hx hy := A.add_mem hx hy
  zero_mem' := A.zero_mem
  inv_mem' _ hx := A.inv_mem hx
  algebraMap_mem' c := A.algebraMap_mem c

private def subOfLeEquiv {A B : IntermediateField K.{u} E.{u}} (hAB : A ≤ B) :
    A ≃ₐ[K.{u}] subOfLe.{u} hAB where
  toFun x := ⟨⟨x.1, hAB x.2⟩, x.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma finrank_subOfLe {A B : IntermediateField K.{u} E.{u}} (hAB : A ≤ B) :
    Module.finrank K.{u} (subOfLe.{u} hAB) = Module.finrank K.{u} A :=
  (subOfLeEquiv.{u} hAB).toLinearEquiv.finrank_eq.symm

/-- Exact degree `[Kr r : K] = 3^r` for every `r : ℕ`. -/
private lemma finrank_Kr_eq (r : ℕ) : Module.finrank K.{u} (Kr.{u} r) = 3 ^ r := by
  classical
  induction r with
  | zero =>
    rw [Kr_zero_eq_bot, IntermediateField.finrank_bot, pow_zero]
  | succ r ih =>
    have : FiniteDimensional K.{u} (Kr.{u} (r + 1)) := finiteDimensional_Kr.{u} (r + 1)
    have : IsGalois K.{u} (Kr.{u} (r + 1)) := isGalois_Kr.{u} (r + 1)
    have : FiniteDimensional K.{u} (Kr.{u} r) := finiteDimensional_Kr.{u} r
    have : IsGalois K.{u} (Kr.{u} r) := isGalois_Kr.{u} r
    obtain ⟨_, s, hs⟩ := galois_cyclic_and_card_pow_three.{u} (Kr.{u} (r + 1))
    have hle1 : Module.finrank K.{u} (Kr.{u} r) ≤ Module.finrank K.{u} (Kr.{u} (r + 1)) :=
      Submodule.finrank_mono (show (Kr.{u} r).toSubmodule ≤ (Kr.{u} (r + 1)).toSubmodule from
        Kr_le_succ.{u} r)
    have hle2 : Module.finrank K.{u} (Kr.{u} (r + 1)) ≤ 3 ^ (r + 1) := finrank_Kr_le.{u} (r + 1)
    rw [ih, hs] at hle1
    rw [hs] at hle2
    have hsr1 : r ≤ s := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hle1
    have hsr2 : s ≤ r + 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hle2
    rcases Nat.lt_or_eq_of_le hsr1 with hlt | rfl
    · have hs_eq : s = r + 1 := by omega
      rw [hs, hs_eq]
    · -- Contradiction if finrank (Kr (r+1)) = 3^r = finrank (Kr r)!
      exfalso
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · -- r = 0: finrank (Kr 1) = 1 means Kr 1 = ⊥, so zeta9 ∈ K!
        have hbot : Kr.{u} 1 = ⊥ := by
          have hsub_eq : (⊥ : IntermediateField K.{u} E.{u}).toSubmodule = (Kr.{u} 1).toSubmodule :=
            Submodule.eq_of_le_of_finrank_eq
              (show (⊥ : IntermediateField K.{u} E.{u}).toSubmodule ≤ (Kr.{u} 1).toSubmodule from
                fun _ hx => (bot_le : (⊥ : IntermediateField K.{u} E.{u}) ≤ Kr.{u} 1) hx)
              (by
                change Module.finrank K.{u} (⊥ : IntermediateField K.{u} E.{u}) = Module.finrank K.{u} (Kr.{u} 1)
                rw [IntermediateField.finrank_bot, hs, pow_zero])
          ext x
          exact (SetLike.ext_iff.mp hsub_eq x).symm
        have hz9_bot : zeta9.{u} ∈ (⊥ : IntermediateField K.{u} E.{u}) := by
          rw [← hbot]
          exact zetaSeq_mem_Kr.{u} 1
        obtain ⟨c, hc⟩ := hz9_bot
        apply zeta9_notMem_K.{u}
        rw [← hc]
        exact algebraMap_K_mem.{u} c
      · -- r ≥ 1: Kr (r+1) = Kr r so zetaSeq (r+1) ∈ Kr r; apply LTE to generator of Gal(Kr r / K)!
        have hEq : Kr.{u} r = Kr.{u} (r + 1) := by
          have hsub_eq : (Kr.{u} r).toSubmodule = (Kr.{u} (r + 1)).toSubmodule :=
            Submodule.eq_of_le_of_finrank_eq
              (show (Kr.{u} r).toSubmodule ≤ (Kr.{u} (r + 1)).toSubmodule from Kr_le_succ.{u} r)
              (by
                change Module.finrank K.{u} (Kr.{u} r) = Module.finrank K.{u} (Kr.{u} (r + 1))
                rw [ih, hs])
          ext x
          exact SetLike.ext_iff.mp hsub_eq x
        have hmem_next : zetaSeq.{u} (r + 1) ∈ Kr.{u} r := by
          rw [hEq]
          exact zetaSeq_mem_Kr.{u} (r + 1)
        obtain ⟨⟨g, hgen⟩, _⟩ := galois_cyclic_and_card_pow_three.{u} (Kr.{u} r)
        let η : Kr.{u} r := ⟨zetaSeq.{u} (r + 1), hmem_next⟩
        have hgη_pow : ((g η : Kr.{u} r) : E.{u}) ^ (3 ^ (r + 2)) = 1 := by
          have h1 : (g η) ^ (3 ^ (r + 2)) = 1 := by
            rw [← map_pow]
            have hη : η ^ (3 ^ (r + 2)) = 1 := by
              apply Subtype.ext
              exact zetaSeq_pow_three_pow_succ.{u} (r + 1)
            rw [hη, map_one]
          exact congrArg Subtype.val h1
        obtain ⟨a, ha1, ha_eq⟩ := eq_pow_zetaSeq_of_pow_eq_one.{u} (r + 1) hgη_pow
        have hgη_eq : g η = η ^ a := Subtype.ext ha_eq
        -- Show 3 ∣ (a - 1) because g fixes zeta3 = η ^ (3 ^ (r + 1))
        have h3_dvd : 3 ∣ a - 1 := by
          have hz3_eq : η ^ (3 ^ (r + 1)) =
              algebraMap K.{u} (Kr.{u} r) (mkK.{u} zeta3.{u} zeta3_mem_K.{u}) := by
            apply Subtype.ext
            exact zetaSeq_pow_three_pow.{u} (r + 1)
          have hfix : g (η ^ (3 ^ (r + 1))) = η ^ (3 ^ (r + 1)) := by
            rw [hz3_eq, AlgEquiv.commutes]
          rw [map_pow, hgη_eq, ← pow_mul, mul_comm, pow_mul, hz3_eq] at hfix
          have hE : zeta3.{u} ^ a = zeta3.{u} := by
            have := congrArg Subtype.val hfix
            simpa [algebraMap_mkK] using this
          have hpow1 : zeta3.{u} ^ (a - 1) = 1 := by
            have hmul : zeta3.{u} * zeta3.{u} ^ (a - 1) = zeta3.{u} * 1 := by
              rw [← pow_succ', Nat.sub_add_cancel ha1, hE, mul_one]
            exact mul_left_cancel₀ (zetaSeq_ne_zero.{u} 0) hmul
          have := (zetaSeq_pow_eq_one_iff.{u} 0 (a - 1)).mp hpow1
          simpa using this
        -- Show (g ^ n) η = η ^ (a ^ n) by induction on n
        have hg_pow_η : ∀ n : ℕ, (g ^ n) η = η ^ (a ^ n) := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [pow_succ', AlgEquiv.mul_apply, ihn, map_pow, hgη_eq, ← pow_mul, ← pow_succ']
        -- Since |Gal(Kr r / K)| = 3^r, g^(3^r) = 1
        have hg_ord : g ^ (3 ^ r) = 1 := by
          have hcard : Fintype.card (Kr.{u} r ≃ₐ[K.{u}] Kr.{u} r) = 3 ^ r := by
            rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, ih]
          rw [← hcard]
          exact pow_card_eq_one
        have hfix_r : η ^ (a ^ (3 ^ r)) = η := by
          rw [← hg_pow_η (3 ^ r), hg_ord]
          rfl
        have hpow_r : zetaSeq.{u} (r + 1) ^ (a ^ (3 ^ r) - 1) = 1 := by
          have hE : zetaSeq.{u} (r + 1) ^ (a ^ (3 ^ r)) = zetaSeq.{u} (r + 1) :=
            congrArg Subtype.val hfix_r
          have h1le : 1 ≤ a ^ (3 ^ r) := one_le_pow₀ ha1
          have hmul : zetaSeq.{u} (r + 1) * zetaSeq.{u} (r + 1) ^ (a ^ (3 ^ r) - 1) =
              zetaSeq.{u} (r + 1) * 1 := by
            rw [← pow_succ', Nat.sub_add_cancel h1le, hE, mul_one]
          exact mul_left_cancel₀ (zetaSeq_ne_zero.{u} (r + 1)) hmul
        have hdvd_r2 : 3 ^ (r + 2) ∣ a ^ (3 ^ r) - 1 :=
          (zetaSeq_pow_eq_one_iff.{u} (r + 1) (a ^ (3 ^ r) - 1)).mp hpow_r
        -- By LTE, 9 ∣ (a - 1)!
        have h9_dvd : 9 ∣ a - 1 := by
          by_contra h9
          exact (lte_three_pow r a ha1 h3_dvd h9).2 hdvd_r2
        -- Therefore g fixes zeta9 = η ^ (3 ^ r)!
        let z9 : Kr.{u} r := η ^ (3 ^ r)
        have hz9_val : (z9 : E.{u}) = zeta9.{u} := zetaSeq_pow_three_pow_diff.{u} r
        have hg_fix_z9 : g z9 = z9 := by
          apply Subtype.ext
          rw [hz9_val]
          have hgz : g z9 = z9 ^ a := by
            change g (η ^ (3 ^ r)) = (η ^ (3 ^ r)) ^ a
            rw [map_pow, hgη_eq, ← pow_mul, mul_comm, pow_mul]
          rw [hgz]
          change (z9 : E.{u}) ^ a = zeta9.{u}
          rw [hz9_val]
          obtain ⟨t, ht⟩ := h9_dvd
          calc zeta9.{u} ^ a = zeta9.{u} * zeta9.{u} ^ (a - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel ha1]
            _ = zeta9.{u} * (zeta9.{u} ^ 9) ^ t := by rw [ht, pow_mul]
            _ = zeta9.{u} := by rw [zeta9_pow_nine.{u}, one_pow, mul_one]
        -- Since g generates Gal(Kr r / K), every automorphism fixes z9, so z9 ∈ K!
        have hall_fix : ∀ τ : (Kr.{u} r ≃ₐ[K.{u}] Kr.{u} r), τ z9 = z9 := by
          intro τ
          obtain ⟨k, rfl⟩ := hgen τ
          have hpow_z : ∀ m : ℤ, (g ^ m) z9 = z9 := by
            intro m
            induction m using Int.induction_on with
            | zero => simp
            | succ n ihn =>
              rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
                pow_succ', AlgEquiv.mul_apply]
              rw [zpow_natCast] at ihn
              rw [ihn, hg_fix_z9]
            | pred n ihn =>
              have hinv : g⁻¹ z9 = z9 := by
                apply g.injective
                simpa using hg_fix_z9.symm
              rw [show -(n : ℤ) - 1 = (-1 : ℤ) + (-(n : ℤ)) by ring, zpow_add, AlgEquiv.mul_apply,
                ihn, zpow_neg_one, hinv]
          exact hpow_z k
        have hz9_fixed : z9 ∈ IntermediateField.fixedField (⊤ : Subgroup (Kr.{u} r ≃ₐ[K.{u}] Kr.{u} r)) := by
          intro ⟨τ, _⟩
          exact hall_fix τ
        have htop_bot : IntermediateField.fixedField (⊤ : Subgroup (Kr.{u} r ≃ₐ[K.{u}] Kr.{u} r)) = ⊥ := by
          have hbot_fix : (⊥ : IntermediateField K.{u} (Kr.{u} r)).fixingSubgroup = ⊤ := by
            ext τ
            simp
          rw [← hbot_fix, IsGalois.fixedField_fixingSubgroup]
        rw [htop_bot] at hz9_fixed
        obtain ⟨c, hc⟩ := hz9_fixed
        apply zeta9_notMem_K.{u}
        have : zeta9.{u} = algebraMap K.{u} E.{u} c := by
          rw [← hz9_val, ← hc]
          rfl
        rw [this]
        exact algebraMap_K_mem.{u} c

/-- Every finite-dimensional intermediate field of `E / K` is one of the `Kr r`. -/
private lemma eq_Kr_of_finiteDimensional (F : IntermediateField K.{u} E.{u})
    [FiniteDimensional K.{u} F] : ∃ r : ℕ, F = Kr.{u} r := by
  classical
  let N : IntermediateField K.{u} E.{u} := IntermediateField.normalClosure K.{u} F E.{u}
  have : IsGalois K.{u} N :=
    { to_normal := inferInstance
      to_isSeparable := inferInstance }
  obtain ⟨_, s, hs⟩ := galois_cyclic_and_card_pow_three.{u} N
  have hFN : F ≤ N := IntermediateField.le_normalClosure F
  let F_N : IntermediateField K.{u} N := subOfLe.{u} hFN
  have hdvd : Module.finrank K.{u} F ∣ 3 ^ s := by
    rw [← hs, ← finrank_subOfLe.{u} hFN]
    exact ⟨Module.finrank F_N N, (Module.finrank_mul_finrank K.{u} F_N N).symm⟩
  rw [Nat.dvd_prime_pow (by decide : Nat.Prime 3)] at hdvd
  obtain ⟨r, _, hfrF⟩ := hdvd
  refine ⟨r, ?_⟩
  -- Compare F and Kr r inside M = normalClosure K (F ⊔ Kr r) E.
  let FK : IntermediateField K.{u} E.{u} := F ⊔ Kr.{u} r
  let L_F : IntermediateField F E.{u} := IntermediateField.adjoin F ({zetaSeq.{u} r} : Set E.{u})
  have hFK_eq : FK = L_F.restrictScalars K.{u} := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · intro x hx
        exact L_F.algebraMap_mem ⟨x, hx⟩
      · rw [Kr, IntermediateField.adjoin_le_iff]
        intro x hx
        simp only [Set.mem_singleton_iff] at hx
        rw [hx]
        exact IntermediateField.subset_adjoin F _ (by simp)
    · intro x hx
      change x ∈ L_F at hx
      have hsub : L_F ≤ IntermediateField.extendScalars (show F ≤ FK from le_sup_left) := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        simp only [Set.mem_singleton_iff] at hy
        rw [hy]
        exact (le_sup_right : Kr.{u} r ≤ FK) (zetaSeq_mem_Kr.{u} r)
      exact hsub hx
  obtain ⟨hfin_LF, _⟩ := restrictScalars_adjoin_finrank.{u} F (zetaSeq.{u} r)
    (Algebra.IsIntegral.isIntegral (R := F) (zetaSeq.{u} r))
  have : FiniteDimensional K.{u} FK := by
    rw [hFK_eq]
    exact hfin_LF
  let M : IntermediateField K.{u} E.{u} := IntermediateField.normalClosure K.{u} FK E.{u}
  have : IsGalois K.{u} M :=
    { to_normal := inferInstance
      to_isSeparable := inferInstance }
  have hFM : F ≤ M := le_sup_left.trans (IntermediateField.le_normalClosure FK)
  have hKM : Kr.{u} r ≤ M := le_sup_right.trans (IntermediateField.le_normalClosure FK)
  let F_M : IntermediateField K.{u} M := subOfLe.{u} hFM
  let K_M : IntermediateField K.{u} M := subOfLe.{u} hKM
  have hcard_eq : Nat.card F_M.fixingSubgroup = Nat.card K_M.fixingSubgroup := by
    have h1 : Module.finrank K.{u} F_M * Nat.card F_M.fixingSubgroup = Module.finrank K.{u} M := by
      rw [IsGalois.card_fixingSubgroup_eq_finrank]
      exact Module.finrank_mul_finrank K.{u} F_M M
    have h2 : Module.finrank K.{u} K_M * Nat.card K_M.fixingSubgroup = Module.finrank K.{u} M := by
      rw [IsGalois.card_fixingSubgroup_eq_finrank]
      exact Module.finrank_mul_finrank K.{u} K_M M
    rw [finrank_subOfLe.{u} hFM, hfrF] at h1
    rw [finrank_subOfLe.{u} hKM, finrank_Kr_eq.{u} r] at h2
    exact mul_left_cancel₀ (by positivity : 3 ^ r ≠ 0) (h1.trans h2.symm)
  obtain ⟨⟨g, hgen⟩, _⟩ := galois_cyclic_and_card_pow_three.{u} M
  have hfix_eq : F_M.fixingSubgroup = K_M.fixingSubgroup :=
    subgroup_eq_of_card_eq_of_cyclic g hgen hcard_eq
  have hsub_eq : F_M = K_M := by
    rw [← IsGalois.fixedField_fixingSubgroup F_M, hfix_eq, IsGalois.fixedField_fixingSubgroup K_M]
  ext x
  constructor
  · intro hx
    have hxM : (⟨x, hFM hx⟩ : M) ∈ F_M := hx
    rw [hsub_eq] at hxM
    exact hxM
  · intro hx
    have hxM : (⟨x, hKM hx⟩ : M) ∈ K_M := hx
    rw [← hsub_eq] at hxM
    exact hxM

/-! ### Part 5: `Kr r` has divisible units modulo torsion -/

/-- Every nonzero element of `Kr r` has a `q`-th root in `Kr r` up to a power of `zetaSeq r`,
for any prime `q`. -/
private lemma exists_prime_root_mod_torsion (r : ℕ) (q : ℕ) (hq : q.Prime)
    (x : Kr.{u} r) (hx : x ≠ 0) :
    ∃ (y : Kr.{u} r) (c : ℕ), y ≠ 0 ∧
      x = (⟨zetaSeq.{u} r, zetaSeq_mem_Kr.{u} r⟩ : Kr.{u} r) ^ c * y ^ q := by
  classical
  have : FiniteDimensional K.{u} (Kr.{u} r) := finiteDimensional_Kr.{u} r
  by_cases hq3 : q = 3
  · subst hq3
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (x : E.{u}) (by decide : 0 < 3)
    by_cases hα_in : α ∈ Kr.{u} r
    · refine ⟨⟨α, hα_in⟩, 0, ?_, ?_⟩
      · intro h0
        have hα0 : α = 0 := congrArg Subtype.val h0
        rw [hα0, zero_pow (by decide)] at hα
        exact hx (Subtype.ext hα.symm)
      · apply Subtype.ext
        simpa using hα.symm
    · -- α ∉ Kr r, so (Kr r)⟮α⟯ = Kr (r + 1)!
      let L_F : IntermediateField (Kr.{u} r) E.{u} :=
        IntermediateField.adjoin (Kr.{u} r) ({α} : Set E.{u})
      let L : IntermediateField K.{u} E.{u} := L_F.restrictScalars K.{u}
      obtain ⟨hfin_L, hfr_mul⟩ := restrictScalars_adjoin_finrank.{u} (Kr.{u} r) α
        (Algebra.IsIntegral.isIntegral (R := Kr.{u} r) α)
      have : FiniteDimensional K.{u} L := hfin_L
      obtain ⟨s, hs⟩ := eq_Kr_of_finiteDimensional.{u} L
      have hKr_le_L : Kr.{u} r ≤ L := fun z hz => L_F.algebraMap_mem ⟨z, hz⟩
      have hKr_lt_L : Kr.{u} r ≠ L := by
        intro heq
        apply hα_in
        rw [heq]
        exact IntermediateField.subset_adjoin (Kr.{u} r) _ (by simp)
      have hdeg_le : (minpoly (Kr.{u} r) α).natDegree ≤ 3 := by
        have hroot : aeval α (X ^ 3 - C x : (Kr.{u} r)[X]) = 0 := by
          simp [hα]
        have hne : (X ^ 3 - C x : (Kr.{u} r)[X]) ≠ 0 :=
          (Polynomial.monic_X_pow_sub_C x (by decide)).ne_zero
        have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd (Kr.{u} r) α hroot) hne
        rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow] at hle
        exact hle
      have hfr_L_eq : Module.finrank K.{u} L = 3 ^ s := by
        rw [hs, finrank_Kr_eq.{u} s]
      have hle_s : 3 ^ s ≤ 3 ^ (r + 1) := by
        rw [← hfr_L_eq, hfr_mul, finrank_Kr_eq.{u} r, pow_succ]
        exact Nat.mul_le_mul_left _ hdeg_le
      have hlt_s : 3 ^ r < 3 ^ s := by
        have hle' : Module.finrank K.{u} (Kr.{u} r) ≤ Module.finrank K.{u} L :=
          Submodule.finrank_mono (show (Kr.{u} r).toSubmodule ≤ L.toSubmodule from hKr_le_L)
        rw [finrank_Kr_eq.{u} r, hfr_L_eq] at hle'
        refine lt_of_le_of_ne hle' ?_
        intro heq
        apply hKr_lt_L
        have hsub_eq : (Kr.{u} r).toSubmodule = L.toSubmodule :=
          Submodule.eq_of_le_of_finrank_eq
            (show (Kr.{u} r).toSubmodule ≤ L.toSubmodule from hKr_le_L)
            (by
              change Module.finrank K.{u} (Kr.{u} r) = Module.finrank K.{u} L
              rw [finrank_Kr_eq.{u} r, hfr_L_eq, heq])
        ext z
        exact SetLike.ext_iff.mp hsub_eq z
      have hs_eq : s = r + 1 := by
        have h1 : s ≤ r + 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hle_s
        have h2 : r < s := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hlt_s
        omega
      have hαM : α ∈ Kr.{u} (r + 1) := by
        rw [← hs_eq, ← hs]
        exact IntermediateField.subset_adjoin (Kr.{u} r) _ (by simp)
      -- Work in M = Kr (r + 1) with order-3 automorphism σ fixing subOfLe (Kr_le_succ r).
      let M := Kr.{u} (r + 1)
      have : FiniteDimensional K.{u} M := finiteDimensional_Kr.{u} (r + 1)
      have : IsGalois K.{u} M := isGalois_Kr.{u} (r + 1)
      let F_M : IntermediateField K.{u} M := subOfLe.{u} (Kr_le_succ.{u} r)
      let H : Subgroup (M ≃ₐ[K.{u}] M) := F_M.fixingSubgroup
      have hH_card : Nat.card H = 3 := by
        have hmul : Module.finrank K.{u} F_M * Nat.card H = Module.finrank K.{u} M := by
          rw [IsGalois.card_fixingSubgroup_eq_finrank]
          exact Module.finrank_mul_finrank K.{u} F_M M
        rw [finrank_subOfLe.{u} (Kr_le_succ.{u} r), finrank_Kr_eq.{u} r, finrank_Kr_eq.{u} (r + 1),
          pow_succ] at hmul
        exact mul_left_cancel₀ (by positivity : 3 ^ r ≠ 0) hmul
      obtain ⟨⟨g, hgen⟩, _⟩ := galois_cyclic_and_card_pow_three.{u} M
      let σ : M ≃ₐ[K.{u}] M := g ^ (3 ^ r)
      have hord_g : orderOf g = 3 ^ (r + 1) := by
        have htop : Subgroup.zpowers g = ⊤ := by ext τ; simp [hgen τ]
        rw [← Nat.card_zpowers, htop, nat_card_top_eq, ← Nat.card_eq_fintype_card,
          IsGalois.card_aut_eq_finrank, finrank_Kr_eq.{u} (r + 1)]
      have hord_σ : orderOf σ = 3 := by
        rw [orderOf_pow' g (by positivity), hord_g, pow_succ]
        have hdvd : 3 ^ r ∣ 3 ^ r * 3 := dvd_mul_right _ _
        rw [Nat.gcd_eq_right hdvd, Nat.mul_div_cancel_left 3 (by positivity)]
      have hH_eq : H = Subgroup.zpowers σ := by
        apply subgroup_eq_of_card_eq_of_cyclic g hgen
        rw [hH_card, Nat.card_zpowers, hord_σ]
      have hσ_mem : σ ∈ H := by rw [hH_eq]; exact Subgroup.mem_zpowers σ
      have hσ_ne_one : σ ≠ 1 := by
        intro h1
        rw [h1, orderOf_one] at hord_σ
        omega
      let η : M := ⟨zetaSeq.{u} (r + 1), zetaSeq_mem_Kr.{u} (r + 1)⟩
      let αM : M := ⟨α, hαM⟩
      have hη_ne : η ≠ 0 := fun h => zetaSeq_ne_zero.{u} (r + 1) (congrArg Subtype.val h)
      have hαM_ne : αM ≠ 0 := by
        intro h0
        have hα0 : α = 0 := congrArg Subtype.val h0
        rw [hα0, zero_pow (by decide)] at hα
        exact hx (Subtype.ext hα.symm)
      have hη3_mem : η ^ 3 ∈ F_M := by
        show ((η ^ 3 : M) : E.{u}) ∈ Kr.{u} r
        rw [SubmonoidClass.coe_pow]
        change zetaSeq.{u} (r + 1) ^ 3 ∈ Kr.{u} r
        rw [zetaSeq_succ_pow]
        exact zetaSeq_mem_Kr.{u} r
      have hα3_mem : αM ^ 3 ∈ F_M := by
        show ((αM ^ 3 : M) : E.{u}) ∈ Kr.{u} r
        rw [SubmonoidClass.coe_pow]
        change α ^ 3 ∈ Kr.{u} r
        rw [hα]
        exact x.2
      have hση_pow : (σ η) ^ 3 = η ^ 3 := by
        rw [← map_pow]
        exact hσ_mem ⟨η ^ 3, hη3_mem⟩
      have hσα_pow : (σ αM) ^ 3 = αM ^ 3 := by
        rw [← map_pow]
        exact hσ_mem ⟨αM ^ 3, hα3_mem⟩
      -- Show σ η ≠ η (otherwise σ fixes all of M = K⟮η⟯, so σ = 1).
      have hση_ne : σ η ≠ η := by
        intro hfix
        apply hσ_ne_one
        have hpow_η : ∀ k : ℤ, (σ ^ k) η = η := by
          intro k
          induction k using Int.induction_on with
          | zero => simp
          | succ n ihn =>
            rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
              pow_succ', AlgEquiv.mul_apply]
            rw [zpow_natCast] at ihn
            rw [ihn, hfix]
          | pred n ihn =>
            have hinv : σ⁻¹ η = η := by
              apply σ.injective
              simpa using hfix.symm
            rw [show -(n : ℤ) - 1 = (-1 : ℤ) + (-(n : ℤ)) by ring, zpow_add, AlgEquiv.mul_apply,
              ihn, zpow_neg_one, hinv]
        have hle_fix : Kr.{u} (r + 1) ≤ (IntermediateField.fixedField (Subgroup.zpowers σ)).map M.val := by
          rw [Kr, IntermediateField.adjoin_le_iff]
          intro z hz
          simp only [Set.mem_singleton_iff] at hz
          rw [hz]
          refine ⟨η, ?_, rfl⟩
          intro ⟨τ, hτ⟩
          obtain ⟨k, rfl⟩ := hτ
          exact hpow_η k
        ext y
        have hy : (y : E.{u}) ∈ (IntermediateField.fixedField (Subgroup.zpowers σ)).map M.val :=
          hle_fix y.2
        obtain ⟨w, hw, hwy⟩ := hy
        have hw_eq : w = y := Subtype.ext hwy
        rw [hw_eq] at hw
        exact congrArg Subtype.val (hw ⟨σ, Subgroup.mem_zpowers σ⟩)
      -- λ = σ η / η is a primitive cube root of unity in M; μ = σ αM / αM is a cube root of unity in M.
      let lam : M := σ η / η
      let mu : M := σ αM / αM
      have hlam3 : lam ^ 3 = 1 := by
        rw [div_pow, hση_pow, div_self (pow_ne_zero 3 hη_ne)]
      have hlam_ne : lam ≠ 1 := by
        intro h1
        exact hση_ne ((div_eq_one_iff_eq hη_ne).mp h1)
      have hmu3 : mu ^ 3 = 1 := by
        rw [div_pow, hσα_pow, div_self (pow_ne_zero 3 hαM_ne)]
      have hlam_sq : lam ^ 2 + lam + 1 = 0 := by
        have hfac : (lam - 1) * (lam ^ 2 + lam + 1) = 0 := by linear_combination hlam3
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hlam_ne)
      have hmu_fac : (mu - 1) * (mu - lam) * (mu - lam ^ 2) = 0 := by
        linear_combination hmu3 - mu ^ 2 * hlam_sq + mu * (lam * hlam_sq) - hlam3
      have hmu_pow : ∃ c : ℕ, mu = lam ^ c := by
        rcases mul_eq_zero.mp hmu_fac with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · exact ⟨0, by rw [pow_zero]; exact sub_eq_zero.mp h1⟩
          · exact ⟨1, by rw [pow_one]; exact sub_eq_zero.mp h2⟩
        · exact ⟨2, sub_eq_zero.mp h3⟩
      obtain ⟨c, hc⟩ := hmu_pow
      let yM : M := αM / η ^ c
      have hσ_yM : σ yM = yM := by
        have hσα_eq : σ αM = αM * lam ^ c := by
          rw [← hc]
          exact ((div_eq_iff hαM_ne).mp rfl).trans (mul_comm _ _)
        have hση_eq : σ η = η * lam :=
          ((div_eq_iff hη_ne).mp rfl).trans (mul_comm _ _)
        have hlam_ne0 : lam ≠ 0 := by
          intro h0; rw [h0, zero_pow (by decide)] at hlam3; exact zero_ne_one hlam3
        simp only [yM, map_div₀, map_pow, hσα_eq, hση_eq, mul_pow]
        field_simp [hη_ne, hlam_ne0]
      -- Since σ fixes yM and H = zpowers σ, yM ∈ fixedField H = F_M, so (yM : E) ∈ Kr r!
      have hpow_yM : ∀ k : ℤ, (σ ^ k) yM = yM := by
        intro k
        induction k using Int.induction_on with
        | zero => simp
        | succ n ihn =>
          rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
            pow_succ', AlgEquiv.mul_apply]
          rw [zpow_natCast] at ihn
          rw [ihn, hσ_yM]
        | pred n ihn =>
          have hinv : σ⁻¹ yM = yM := by
            apply σ.injective
            simpa using hσ_yM.symm
          rw [show -(n : ℤ) - 1 = (-1 : ℤ) + (-(n : ℤ)) by ring, zpow_add, AlgEquiv.mul_apply,
            ihn, zpow_neg_one, hinv]
      have hyM_mem : yM ∈ F_M := by
        rw [← IsGalois.fixedField_fixingSubgroup F_M]
        intro ⟨τ, hτ⟩
        change τ ∈ H at hτ
        rw [hH_eq] at hτ
        obtain ⟨k, rfl⟩ := hτ
        exact hpow_yM k
      refine ⟨⟨(yM : E.{u}), hyM_mem⟩, c, ?_, ?_⟩
      · intro h0
        have hyM0 : yM = 0 := Subtype.ext (congrArg (fun z : Kr.{u} r => (z : E.{u})) h0)
        exact hαM_ne ((div_eq_zero_iff.mp hyM0).resolve_right (pow_ne_zero c hη_ne))
      · apply Subtype.ext
        change (x : E.{u}) = zetaSeq.{u} r ^ c * (α / zetaSeq.{u} (r + 1) ^ c) ^ 3
        rw [div_pow, ← pow_mul, mul_comm c 3, pow_mul, zetaSeq_succ_pow, hα]
        field_simp [zetaSeq_ne_zero.{u} r]
  · -- Prime q ≠ 3: show X^q - C x has a linear factor over Kr r!
    let P : (Kr.{u} r)[X] := X ^ q - C x
    have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C x hq.ne_zero
    have hP_ne : P ≠ 0 := hP_monic.ne_zero
    have hP_deg : P.natDegree = q := by
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
    let S := UniqueFactorizationMonoid.normalizedFactors P
    have hS_prod : Associated S.prod P :=
      UniqueFactorizationMonoid.prod_normalizedFactors hP_ne
    have hS_ne_zero : ∀ f ∈ S, f ≠ 0 := fun f hf =>
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf).ne_zero
    have assoc_deg : ∀ {p₁ p₂ : (Kr.{u} r)[X]}, Associated p₁ p₂ → p₁.natDegree = p₂.natDegree := by
      rintro p₁ p₂ ⟨u, rfl⟩
      rcases eq_or_ne p₁ 0 with rfl | hp1
      · simp
      · have hu_ne : (u : (Kr.{u} r)[X]) ≠ 0 := u.isUnit.ne_zero
        have hu_deg : (u : (Kr.{u} r)[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
        rw [Polynomial.natDegree_mul hp1 hu_ne, hu_deg, add_zero]
    have hsum : (S.map Polynomial.natDegree).sum = q := by
      have hdeg_eq : S.prod.natDegree = P.natDegree := assoc_deg hS_prod
      rw [Polynomial.natDegree_multiset_prod S (fun h => hS_ne_zero 0 h rfl)] at hdeg_eq
      rw [hdeg_eq, hP_deg]
    -- Every irreducible factor f ∈ S has natDegree = 3^k for some k!
    have hdeg_pow3 : ∀ f ∈ S, ∃ k : ℕ, f.natDegree = 3 ^ k := by
      intro f hf
      have hirr : Irreducible f := UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf
      have hf_deg_pos : 0 < f.natDegree := hirr.natDegree_pos
      have hmap_deg : (f.map (algebraMap (Kr.{u} r) E.{u})).degree ≠ 0 := by
        rw [Polynomial.degree_map_eq_of_injective (algebraMap (Kr.{u} r) E.{u}).injective]
        intro h0
        have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
        omega
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hmap_deg
      have haeval : aeval α f = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact hα
      have hdvd_f : minpoly (Kr.{u} r) α ∣ f := minpoly.dvd (Kr.{u} r) α haeval
      have hmin_not_unit : ¬ IsUnit (minpoly (Kr.{u} r) α) := by
        intro hu
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hpos := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := Kr.{u} r) α)
        omega
      have hassoc : Associated (minpoly (Kr.{u} r) α) f := by
        obtain ⟨g, hg⟩ := hdvd_f
        rcases hirr.isUnit_or_isUnit hg with hu | hu
        · exact absurd hu hmin_not_unit
        · exact ⟨hu.unit, by rw [IsUnit.unit_spec, hg]⟩
      have hdeg_eq : (minpoly (Kr.{u} r) α).natDegree = f.natDegree := assoc_deg hassoc
      let L_F : IntermediateField (Kr.{u} r) E.{u} :=
        IntermediateField.adjoin (Kr.{u} r) ({α} : Set E.{u})
      let L : IntermediateField K.{u} E.{u} := L_F.restrictScalars K.{u}
      obtain ⟨hfin_L, hfr_L⟩ := restrictScalars_adjoin_finrank.{u} (Kr.{u} r) α
        (Algebra.IsIntegral.isIntegral (R := Kr.{u} r) α)
      have : FiniteDimensional K.{u} L := hfin_L
      obtain ⟨s, hs⟩ := eq_Kr_of_finiteDimensional.{u} L
      have hmul : 3 ^ r * f.natDegree = 3 ^ s := by
        rw [← finrank_Kr_eq.{u} r, ← hdeg_eq, ← hfr_L]
        change Module.finrank K.{u} L = 3 ^ s
        rw [hs, finrank_Kr_eq.{u} s]
      have hdvd3 : f.natDegree ∣ 3 ^ s := ⟨3 ^ r, by rw [← hmul, mul_comm]⟩
      rw [Nat.dvd_prime_pow (by decide : Nat.Prime 3)] at hdvd3
      obtain ⟨k, _, hk⟩ := hdvd3
      exact ⟨k, hk⟩
    -- If no factor has natDegree = 1, then 3 divides every term in the sum, so 3 ∣ q, contradiction!
    have hex_deg1 : ∃ f ∈ S, f.natDegree = 1 := by
      by_contra hno
      push Not at hno
      have h3_dvd_all : ∀ d ∈ S.map Polynomial.natDegree, 3 ∣ d := by
        intro d hd
        rw [Multiset.mem_map] at hd
        obtain ⟨f, hf, rfl⟩ := hd
        obtain ⟨k, hk⟩ := hdeg_pow3 f hf
        have hk_ne : k ≠ 0 := by
          intro h0
          rw [h0, pow_zero] at hk
          exact hno f hf hk
        rw [hk]
        exact dvd_pow_self 3 hk_ne
      have h3_dvd_q : 3 ∣ q := by
        rw [← hsum]
        exact Multiset.dvd_sum h3_dvd_all
      rcases (Nat.dvd_prime hq).mp h3_dvd_q with h1 | h3
      · omega
      · exact hq3 h3.symm
    obtain ⟨f, hf, hf_deg⟩ := hex_deg1
    have hf_dvd : f ∣ P := (Multiset.dvd_prod hf).trans hS_prod.dvd
    have hf_eq : f = C (f.coeff 1) * X + C (f.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hf_deg)
    have hc1_ne : f.coeff 1 ≠ 0 := by
      rw [← hf_deg, ← Polynomial.leadingCoeff]
      exact Polynomial.leadingCoeff_ne_zero.mpr (hS_ne_zero f hf)
    let y : Kr.{u} r := -(f.coeff 0) / f.coeff 1
    have hfy : f.eval y = 0 := by
      rw [hf_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_C]
      simp only [y]
      field_simp [hc1_ne]
      ring
    have hPy : P.eval y = 0 := by
      obtain ⟨g, hg⟩ := hf_dvd
      rw [hg, Polynomial.eval_mul, hfy, zero_mul]
    have hyq : y ^ q = x := by
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] at hPy
      exact sub_eq_zero.mp hPy
    refine ⟨y, 0, ?_, ?_⟩
    · intro h0
      rw [h0, zero_pow hq.ne_zero] at hyq
      exact hx hyq.symm
    · rw [pow_zero, one_mul, hyq]

/-- `Kr r` has divisible units modulo torsion. -/
private lemma rootableBy_Kr (r : ℕ) :
    Nonempty (RootableBy ((Kr.{u} r)ˣ ⧸ CommGroup.torsion (Kr.{u} r)ˣ) ℕ) := by
  classical
  refine ⟨rootableByOfPowLeftSurj _ _ ?_⟩
  intro n hn
  -- Strong induction on n ≥ 1.
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · intro g; exact ⟨g, pow_one g⟩
    · obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd hn1
      obtain ⟨m, rfl⟩ := hq_dvd
      have hm_ne : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hn; exact hn rfl
      have hm_lt : m < q * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm_ne) hq.one_lt
      intro g
      obtain ⟨g1, hg1⟩ := ih m hm_lt hm_ne g
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective g1
      obtain ⟨y, c, hy_ne, hxy⟩ := exists_prime_root_mod_torsion.{u} r q hq (u : Kr.{u} r) u.ne_zero
      let yu : (Kr.{u} r)ˣ := Units.mk0 y hy_ne
      let zu : (Kr.{u} r)ˣ := Units.mk0 ⟨zetaSeq.{u} r, zetaSeq_mem_Kr.{u} r⟩
        (fun h => zetaSeq_ne_zero.{u} r (congrArg Subtype.val h))
      have hzu_tors : zu ^ c ∈ CommGroup.torsion (Kr.{u} r)ˣ := by
        rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
        refine ⟨3 ^ (r + 1), by positivity, ?_⟩
        apply Units.ext
        apply Subtype.ext
        change (zetaSeq.{u} r ^ c) ^ (3 ^ (r + 1)) = 1
        rw [← pow_mul, mul_comm, pow_mul, zetaSeq_pow_three_pow_succ.{u} r, one_pow]
      have hu_eq : u = zu ^ c * yu ^ q := by
        apply Units.ext
        exact hxy
      have hmk_eq : (QuotientGroup.mk yu : (Kr.{u} r)ˣ ⧸ CommGroup.torsion (Kr.{u} r)ˣ) ^ q =
          QuotientGroup.mk u := by
        rw [hu_eq, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hzu_tors, one_mul,
          ← QuotientGroup.mk_pow]
      refine ⟨QuotientGroup.mk yu, ?_⟩
      dsimp only at hg1 ⊢
      rw [pow_mul, hmk_eq, hg1]

/-! ### Part 6: `K` satisfies `DivisibleModuloTorsion` -/

private lemma divisibleModuloTorsion_K : OMA.S_mo_511709.DivisibleModuloTorsion K.{u} := by
  intro L _ _ _
  -- Embed L into E over K via IsAlgClosed.lift.
  let φ : L →ₐ[K.{u}] E.{u} := IsAlgClosed.lift
  let F : IntermediateField K.{u} E.{u} := φ.fieldRange
  let eLF : L ≃ₐ[K.{u}] F := AlgEquiv.ofInjectiveField φ
  have : FiniteDimensional K.{u} F := Module.Finite.equiv eLF.toLinearEquiv
  obtain ⟨r, hr⟩ := eq_Kr_of_finiteDimensional.{u} F
  let eLKr : L ≃ₐ[K.{u}] Kr.{u} r := eLF.trans (IntermediateField.equivOfEq hr)
  let eU : Lˣ ≃* (Kr.{u} r)ˣ := Units.mapEquiv eLKr.toRingEquiv.toMulEquiv
  have htors1 : CommGroup.torsion Lˣ ≤ (CommGroup.torsion (Kr.{u} r)ˣ).comap eU.toMonoidHom := by
    intro x hx
    rw [Subgroup.mem_comap, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one] at hx
    obtain ⟨n, hn, hxn⟩ := hx
    exact ⟨n, hn, by rw [← map_pow, hxn, map_one]⟩
  have htors2 : CommGroup.torsion (Kr.{u} r)ˣ ≤ (CommGroup.torsion Lˣ).comap eU.symm.toMonoidHom := by
    intro y hy
    rw [Subgroup.mem_comap, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one] at hy
    obtain ⟨n, hn, hyn⟩ := hy
    exact ⟨n, hn, by rw [← map_pow, hyn, map_one]⟩
  let f1 : (Lˣ ⧸ CommGroup.torsion Lˣ) →* ((Kr.{u} r)ˣ ⧸ CommGroup.torsion (Kr.{u} r)ˣ) :=
    QuotientGroup.map (CommGroup.torsion Lˣ) (CommGroup.torsion (Kr.{u} r)ˣ) eU.toMonoidHom htors1
  let f2 : ((Kr.{u} r)ˣ ⧸ CommGroup.torsion (Kr.{u} r)ˣ) →* (Lˣ ⧸ CommGroup.torsion Lˣ) :=
    QuotientGroup.map (CommGroup.torsion (Kr.{u} r)ˣ) (CommGroup.torsion Lˣ) eU.symm.toMonoidHom htors2
  have hf21 : ∀ g, f2 (f1 g) = g := by
    intro g
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective g
    simp [f1, f2]
  obtain ⟨hR⟩ := rootableBy_Kr.{u} r
  refine ⟨rootableByOfPowLeftSurj _ _ ?_⟩
  intro n hn g
  have hroot : (RootableBy.root (f1 g) n) ^ n = f1 g := RootableBy.root_cancel (f1 g) hn
  refine ⟨f2 (RootableBy.root (f1 g) n), ?_⟩
  dsimp only
  rw [← map_pow, hroot, hf21]

end

end MO511709Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511709.main) := by
  intro h
  exact MO511709Disproof.not_listedClass_K
    ((h MO511709Disproof.K).2.mp MO511709Disproof.divisibleModuloTorsion_K)

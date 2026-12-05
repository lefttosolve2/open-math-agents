import OMAStatements.S_mo_498644
open OMA.S_mo_498644
namespace OMAAux_S_mo_498644

theorem main_aux :
    ∀ (K : Type) [Field K] [CharZero K],
      (∀ m : ℕ, 0 < m → ∃ ζ : K, IsPrimitiveRoot ζ m) →
      ∀ a : K, (∀ b : K, ∀ d : ℕ, 2 ≤ d → b ^ d ≠ a) →
      ∀ n : ℕ, 1 ≤ n →
        Irreducible (1 - LaurentPolynomial.C a * LaurentPolynomial.T (n : ℤ) :
          LaurentPolynomial K)  := by
  intro K _ _ hroots a ha n hn
  have ha0 : a ≠ 0 := fun h => ha 0 2 le_rfl (by rw [h]; ring)
  obtain ⟨c, hcdef⟩ : ∃ c : K, c = a⁻¹ := ⟨_, rfl⟩
  have hc : ∀ b : K, ∀ d, 2 ≤ d → b ^ d ≠ c := fun b d hd h =>
    ha b⁻¹ d hd (by rw [inv_pow, h, hcdef, inv_inv])
  have hc0 : c ≠ 0 := by rw [hcdef]; exact inv_ne_zero ha0
  have hn0 : n ≠ 0 := by omega
  have hirr : Irreducible (Polynomial.X ^ n - Polynomial.C c : Polynomial K) := by
    have hm : (Polynomial.X ^ n - Polynomial.C c : Polynomial K).Monic := Polynomial.monic_X_pow_sub_C c hn0
    have hnu : ¬ IsUnit (Polynomial.X ^ n - Polynomial.C c : Polynomial K) :=
      Polynomial.not_isUnit_of_natDegree_pos _ (by rw [Polynomial.natDegree_X_pow_sub_C]; omega)
    obtain ⟨p, hpm, hpirr, hpdvd⟩ := Polynomial.exists_monic_irreducible_factor _ hnu
    haveI := Fact.mk hpirr
    have hroot : (AdjoinRoot.root p) ^ n = algebraMap K (AdjoinRoot p) c := by
      have := AdjoinRoot.mk_eq_zero.mpr hpdvd
      rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at this
      exact this
    have hfin : Module.finrank K (AdjoinRoot p) = p.natDegree := by
      rw [(AdjoinRoot.powerBasis hpirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    obtain ⟨β, hβ⟩ : ∃ β : K, β = Algebra.norm K (AdjoinRoot.root p) := ⟨_, rfl⟩
    have hN : β ^ n = c ^ p.natDegree := by
      rw [hβ, ← map_pow, hroot, Algebra.norm_algebraMap, hfin]
    have hle : p.natDegree ≤ n := by
      have := Polynomial.natDegree_le_of_dvd hpdvd hm.ne_zero
      rwa [Polynomial.natDegree_X_pow_sub_C] at this
    have hdeg : p.natDegree = n := by
      by_contra hne
      obtain ⟨d, hd⟩ : ∃ d, d = p.natDegree := ⟨_, rfl⟩
      have hdpos : 0 < d := hd ▸ hpirr.natDegree_pos
      have hdlt : d < n := by omega
      obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd d n := ⟨_, rfl⟩
      obtain ⟨m, hm'⟩ : g ∣ n := hg ▸ Nat.gcd_dvd_right d n
      have hg0 : 0 < g := hg ▸ Nat.gcd_pos_of_pos_left _ hdpos
      have hgd : g ≤ d := hg ▸ Nat.le_of_dvd hdpos (Nat.gcd_dvd_left d n)
      have hm2 : 2 ≤ m := by
        rcases m with _ | _ | m
        · rw [mul_zero] at hm'; omega
        · rw [zero_add, mul_one] at hm'; omega
        · omega
      have hbez : (g : ℤ) = (d : ℤ) * Nat.gcdA d n + (n : ℤ) * Nat.gcdB d n := by
        rw [hg]; exact Nat.gcd_eq_gcd_ab d n
      obtain ⟨A, hA⟩ : ∃ A : ℤ, A = Nat.gcdA d n := ⟨_, rfl⟩
      obtain ⟨B, hB⟩ : ∃ B : ℤ, B = Nat.gcdB d n := ⟨_, rfl⟩
      rw [← hA, ← hB] at hbez
      have h1 : c ^ ((d : ℤ) * A) = (β ^ A) ^ n := by
        rw [zpow_mul, zpow_natCast, hd, ← hN, ← zpow_natCast β n, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      have h2 : c ^ ((n : ℤ) * B) = (c ^ B) ^ n := by
        rw [mul_comm, zpow_mul, zpow_natCast]
      obtain ⟨γ, hγ⟩ : ∃ γ : K, γ = β ^ A * c ^ B := ⟨_, rfl⟩
      have hγg : c ^ g = γ ^ n := by
        rw [← zpow_natCast c g, hbez, zpow_add₀ hc0, h1, h2, hγ, mul_pow]
      have hγ0 : γ ≠ 0 := by
        intro h
        rw [h, zero_pow hn0] at hγg
        exact pow_ne_zero _ hc0 hγg
      have hω : (c / γ ^ m) ^ g = 1 := by
        rw [div_pow, ← pow_mul, mul_comm m g, ← hm', hγg, div_self (pow_ne_zero _ hγ0)]
      obtain ⟨ζ, hζ⟩ := hroots n (by omega)
      have hζg : IsPrimitiveRoot (ζ ^ m) g := hζ.pow (by omega) (by rw [hm', mul_comm])
      haveI : NeZero g := ⟨hg0.ne'⟩
      obtain ⟨i, _, hi⟩ := hζg.eq_pow_of_pow_eq_one hω
      apply hc (ζ ^ i * γ) m hm2
      rw [mul_pow, ← pow_mul, mul_comm i m, pow_mul, hi, div_mul_cancel₀ _ (pow_ne_zero _ hγ0)]
    have heq : (Polynomial.X ^ n - Polynomial.C c : Polynomial K) = p :=
      Polynomial.eq_of_monic_of_dvd_of_natDegree_le hpm hm hpdvd (by rw [Polynomial.natDegree_X_pow_sub_C, hdeg])
    rw [heq]; exact hpirr
  obtain ⟨q, hq⟩ : ∃ q : Polynomial K, q = 1 - Polynomial.C a * Polynomial.X ^ n := ⟨_, rfl⟩
  have hqirr : Irreducible q := by
    have h1 : q = Polynomial.C (-a) * (Polynomial.X ^ n - Polynomial.C c) := by
      have h2 : Polynomial.C a * Polynomial.C c = 1 := by
        rw [← Polynomial.C_mul, hcdef, mul_inv_cancel₀ ha0, Polynomial.C_1]
      rw [hq, Polynomial.C_neg]
      linear_combination -h2
    rw [h1]
    exact (irreducible_isUnit_mul (Polynomial.isUnit_C.mpr (neg_ne_zero.mpr ha0).isUnit)).mpr hirr
  have hqp : Prime q := hqirr.prime
  have hdisj : Disjoint (Submonoid.powers (Polynomial.X : Polynomial K) : Set (Polynomial K))
      (Ideal.span {q} : Set (Polynomial K)) := by
    rw [Set.disjoint_left]
    rintro x ⟨k, rfl⟩ hx
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hx
    obtain ⟨r, hr⟩ := hqp.dvd_of_dvd_pow hx
    have h0 : r.eval 0 = 0 := by
      have := congrArg (Polynomial.eval 0) hr
      rw [Polynomial.eval_X, Polynomial.eval_mul, hq] at this
      simp [zero_pow hn0] at this
      exact this.symm
    obtain ⟨s, rfl⟩ : Polynomial.X ∣ r := Polynomial.X_dvd_iff.mpr (by rwa [Polynomial.coeff_zero_eq_eval_zero])
    have : q * s = 1 := mul_left_cancel₀ (Polynomial.X_ne_zero (R := K)) (by rw [mul_one]; linear_combination -hr)
    exact hqirr.not_isUnit ⟨⟨q, s, this, (mul_comm s q).trans this⟩, rfl⟩
  have hprime : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hqp.ne_zero).mpr hqp
  have hmap := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (Polynomial.X : Polynomial K))
    (LaurentPolynomial K) _ hprime hdisj
  rw [Ideal.map_span, Set.image_singleton] at hmap
  have himg : algebraMap (Polynomial K) (LaurentPolynomial K) q
      = 1 - LaurentPolynomial.C a * LaurentPolynomial.T (n : ℤ) := by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, hq, map_sub, map_one, Polynomial.toLaurent_C_mul_X_pow]
  have hne : algebraMap (Polynomial K) (LaurentPolynomial K) q ≠ 0 := by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, Ne, Polynomial.toLaurent_eq_zero]
    exact hqp.ne_zero
  rw [← himg]
  exact ((Ideal.span_singleton_prime hne).mp hmap).irreducible
end OMAAux_S_mo_498644

theorem OMA.solution : type_of% @OMA.S_mo_498644.main := by exact @OMAAux_S_mo_498644.main_aux

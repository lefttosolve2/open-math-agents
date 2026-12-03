import OMAReductions.R_mo_344265_R1
import Mathlib

-- Step mo-344265.R1.H1: hypothesis H1 of reduction mo-344265.R1 (Lindemann: pi is transcendental)

/-!
Transcendence of `π` (step `mo-344265.R1.H1`).

Proof (Lindemann, Hermite): if `π` were algebraic, so would be `γ = π i`, a root of a nonzero
integer polynomial `q` with leading coefficient `a` and complex roots `α₁, …, αₘ`. Since
`1 + exp γ = 0`, the product `∏ (1 + exp αᵢ)` vanishes; expanding it gives
`k + ∑ exp βₛ = 0` over the nonzero subset sums `βₛ`, where `k ≥ 1` counts the zero subset sums.
The analytic part of Lindemann-Weierstrass in Mathlib (`LindemannWeierstrass.exp_polynomial_approx`)
applied to an integer polynomial `f` vanishing at the nonzero `βₛ` (with `f 0 ≠ 0`) gives, for large
primes `p`, integers `nₚ` with `p ∤ nₚ` and integer polynomials `gₚ` such that `nₚ exp βₛ` is very
close to `p gₚ(βₛ)`. The number `aᴰ (nₚ k + p ∑ gₚ(βₛ))` is an integer, because power sums of the
`a βₛ` are symmetric integer polynomials in the algebraic integers `a αᵢ` (fundamental theorem of
symmetric polynomials); it is nonzero modulo `p`, yet smaller than `1` in absolute value.
-/

namespace OMA.P344265

open Polynomial Finset Complex

/-- A symmetric integer polynomial evaluated at numbers whose elementary symmetric
functions are integers is an integer. -/
lemma sym_int {m : ℕ} (e : Fin m → ℂ) (he : ∀ j, ∃ z : ℤ, (univ.val.map e).esymm j = z)
    (φ : MvPolynomial (Fin m) ℤ) (hφ : φ.IsSymmetric) :
    ∃ z : ℤ, MvPolynomial.aeval e φ = z := by
  obtain ⟨ψ, hψ⟩ := MvPolynomial.esymmAlgHom_surjective ℤ (σ := Fin m) (n := m) (by simp)
    ⟨φ, hφ⟩
  have h1 : φ = MvPolynomial.aeval (fun i : Fin m => MvPolynomial.esymm (Fin m) ℤ (i + 1)) ψ := by
    have := congrArg Subtype.val hψ
    rw [MvPolynomial.esymmAlgHom_apply] at this
    exact this.symm
  choose z hz using he
  refine ⟨MvPolynomial.eval (fun i : Fin m => z (i + 1)) ψ, ?_⟩
  rw [h1, MvPolynomial.aeval_eq_bind₁, MvPolynomial.aeval_bind₁]
  simp only [MvPolynomial.aeval_esymm_eq_multiset_esymm, hz]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval]
  rw [show (algebraMap ℤ ℂ) = Int.castRingHom ℂ from rfl]
  rw [MvPolynomial.coe_eval₂Hom]
  have := MvPolynomial.eval₂_comp_left (Int.castRingHom ℂ) (RingHom.id ℤ)
    (fun i : Fin m => z (i + 1)) ψ
  rw [RingHom.comp_id] at this
  rw [eq_intCast] at this
  rw [this]
  rfl

lemma esymm_map_mul (s : Multiset ℂ) (c : ℂ) (j : ℕ) :
    (s.map (fun x => c * x)).esymm j = c ^ j * s.esymm j := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_map, Multiset.map_map, ← Multiset.sum_map_mul_left]
  apply congrArg
  apply Multiset.map_congr rfl
  intro t ht
  rw [Multiset.mem_powersetCard] at ht
  simp only [Function.comp_apply]
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, ht.2, Multiset.map_id']

/-- The sum over all subsets of the `j`-th power of the subset sums. -/
noncomputable def Psi (m j : ℕ) : MvPolynomial (Fin m) ℤ :=
  ∑ S : Finset (Fin m), (∑ i ∈ S, MvPolynomial.X i) ^ j

lemma Psi_symm (m j : ℕ) : (Psi m j).IsSymmetric := by
  intro σ
  unfold Psi
  simp only [map_sum, map_pow, MvPolynomial.rename_X]
  apply Fintype.sum_equiv (Equiv.finsetCongr σ)
  intro S
  simp only [Equiv.finsetCongr_apply]
  rw [Finset.sum_map]
  rfl

lemma aeval_Psi {m : ℕ} (e : Fin m → ℂ) (j : ℕ) :
    MvPolynomial.aeval e (Psi m j) = ∑ S : Finset (Fin m), (∑ i ∈ S, e i) ^ j := by
  unfold Psi
  simp [map_sum, map_pow]

lemma esymm_roots_int (q : ℤ[X]) (j : ℕ) :
    ∃ z : ℤ, ((q.aroots ℂ).map (fun x => (q.leadingCoeff : ℂ) * x)).esymm j = z := by
  rw [esymm_map_mul]
  have hinj : Function.Injective (algebraMap ℤ ℂ) := (algebraMap ℤ ℂ).injective_int
  have hdeg : (q.map (algebraMap ℤ ℂ)).natDegree = q.natDegree :=
    natDegree_map_eq_of_injective hinj q
  have hcard : Multiset.card (q.map (algebraMap ℤ ℂ)).roots = (q.map (algebraMap ℤ ℂ)).natDegree :=
    IsAlgClosed.card_roots_eq_natDegree
  have hlc : (q.map (algebraMap ℤ ℂ)).leadingCoeff = (q.leadingCoeff : ℂ) := by
    rw [leadingCoeff_map_of_injective hinj]; rfl
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨1, by simp [Multiset.esymm]⟩
  by_cases hjn : j ≤ q.natDegree
  · have hv := coeff_eq_esymm_roots_of_card hcard (k := q.natDegree - j) (by omega)
    rw [hdeg, show q.natDegree - (q.natDegree - j) = j by omega, hlc, coeff_map] at hv
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    refine ⟨q.leadingCoeff ^ j' * (-1) ^ (j' + 1) * q.coeff (q.natDegree - (j' + 1)), ?_⟩
    have hsq : ((-1 : ℂ) ^ (j' + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hv' : ((q.coeff (q.natDegree - (j' + 1)) : ℤ) : ℂ) = (q.leadingCoeff : ℂ) *
        (-1) ^ (j' + 1) * (q.aroots ℂ).esymm (j' + 1) := hv
    push_cast
    linear_combination (-((q.leadingCoeff : ℂ) ^ j' * (-1) ^ (j' + 1))) * hv' +
      (-((q.leadingCoeff : ℂ) ^ (j' + 1) * (q.aroots ℂ).esymm (j' + 1))) * hsq
  · refine ⟨0, ?_⟩
    have : (q.aroots ℂ).esymm j = 0 := by
      unfold Multiset.esymm
      rw [Multiset.powersetCard_eq_empty]
      · simp
      · rw [aroots, hcard, hdeg]; omega
    rw [this]; simp

lemma key_bound {x A T K : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) (hT : 0 ≤ T) (hK : K = x * (A + 1))
    (hTK : T < 1 / K) (hK0 : 0 < K) : x * A * T < 1 := by
  have h1 : x * A * T ≤ K * T := by
    rw [hK]
    apply mul_le_mul_of_nonneg_right _ hT
    apply mul_le_mul_of_nonneg_left _ hx
    linarith
  calc x * A * T ≤ K * T := h1
    _ < K * (1 / K) := mul_lt_mul_of_pos_left hTK hK0
    _ = 1 := mul_one_div_cancel hK0.ne'

theorem pi_transcendental : Transcendental ℚ (Real.pi : ℂ) := by
  classical
  intro hπ
  have hπZ : IsAlgebraic ℤ (Real.pi : ℂ) := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr hπ
  have hI : IsAlgebraic ℤ Complex.I := by
    refine ⟨X ^ 2 + 1, ?_, ?_⟩
    · intro h
      have := congrArg (Polynomial.eval 0) h
      simp at this
    · simp
  have hγ : IsAlgebraic ℤ ((Real.pi : ℂ) * Complex.I) :=
    (Subalgebra.algebraicClosure ℤ ℂ).mul_mem hπZ hI
  obtain ⟨q, hq0, hqγ⟩ := hγ
  set a : ℤ := q.leadingCoeff with ha_def
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  set R := q.aroots ℂ with hR
  set l := R.toList with hl
  set m := l.length with hm
  let α : Fin m → ℂ := fun i => l.get i
  have hα : univ.val.map α = R := by
    rw [Fin.univ_val_map]
    simp only [α]
    rw [List.ofFn_get, hl, Multiset.coe_toList]
  have hroot : ∀ i, aeval (α i) q = 0 := by
    intro i
    have : α i ∈ R := by rw [← hα]; exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (mem_univ _))
    exact (mem_aroots.mp this).2
  have hγR : (Real.pi : ℂ) * Complex.I ∈ R := mem_aroots.mpr ⟨hq0, hqγ⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i, α i = (Real.pi : ℂ) * Complex.I := by
    rw [← hα] at hγR
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hγR
    exact ⟨i, hi⟩
  let β : Finset (Fin m) → ℂ := fun S => ∑ i ∈ S, α i
  have hsum0 : ∑ S : Finset (Fin m), exp (β S) = 0 := by
    have h1 : ∏ i : Fin m, (1 + exp (α i)) = 0 := by
      apply Finset.prod_eq_zero (mem_univ i₀)
      rw [hi₀, exp_pi_mul_I]; ring
    rw [Finset.prod_one_add, Finset.powerset_univ] at h1
    simpa only [β, exp_sum] using h1
  set Z := univ.filter (fun S : Finset (Fin m) => β S = 0) with hZ
  set NZ := univ.filter (fun S : Finset (Fin m) => ¬ β S = 0) with hNZ
  set k := Z.card with hk
  have hk1 : 1 ≤ k := Finset.card_pos.mpr ⟨∅, by simp [hZ, β]⟩
  have hcardU : (univ : Finset (Finset (Fin m))).card = 2 ^ m := by
    simp [Finset.card_univ, Fintype.card_finset]
  have hk2 : k ≤ 2 ^ m := hcardU ▸ card_filter_le _ _
  have hNZc : NZ.card ≤ 2 ^ m := hcardU ▸ card_filter_le _ _
  have hsplit : (k : ℂ) + ∑ S ∈ NZ, exp (β S) = 0 := by
    rw [← hsum0, ← Finset.sum_filter_add_sum_filter_not univ (fun S => β S = 0)]
    congr 1
    rw [Finset.sum_congr rfl (fun S hS => by rw [(mem_filter.mp hS).2, exp_zero])]
    simp [hk, hZ]
  have hβalg : ∀ S, IsAlgebraic ℤ (β S) := fun S =>
    Subalgebra.sum_mem (Subalgebra.algebraicClosure ℤ ℂ) (fun i _ => ⟨q, hq0, hroot i⟩)
  have hQ : ∀ S ∈ NZ, ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.eval 0 ≠ 0 ∧ aeval (β S) Q = 0 := by
    intro S hS
    have hβ0 : β S ≠ 0 := (mem_filter.mp hS).2
    obtain ⟨P, hP0, hPβ⟩ := hβalg S
    refine ⟨P /ₘ (X - C 0) ^ P.rootMultiplicity 0, ?_, ?_, ?_⟩
    · intro h
      have := eval_divByMonic_pow_rootMultiplicity_ne_zero (0 : ℤ) hP0
      rw [h, eval_zero] at this; exact this rfl
    · exact eval_divByMonic_pow_rootMultiplicity_ne_zero 0 hP0
    · have h := pow_mul_divByMonic_rootMultiplicity_eq P 0
      have h2 := congrArg (aeval (β S)) h
      rw [hPβ, map_mul, map_pow] at h2
      simp only [aeval_X, map_zero, sub_zero] at h2
      have h3 := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hβ0)
      simpa using h3
  choose! Qf hQf0 hQfe hQfβ using hQ
  set f := ∏ S ∈ NZ, Qf S with hf
  have hf0 : f ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun S hS => hQf0 S hS)
  have hfe : f.eval 0 ≠ 0 := by
    rw [hf, eval_prod]; exact Finset.prod_ne_zero_iff.mpr (fun S hS => hQfe S hS)
  have hfroot : ∀ S ∈ NZ, β S ∈ f.aroots ℂ := by
    intro S hS
    refine mem_aroots.mpr ⟨hf0, ?_⟩
    rw [hf, map_prod]
    exact Finset.prod_eq_zero hS (hQfβ S hS)
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hfe
  let e : Fin m → ℂ := fun i => (a : ℂ) * α i
  have he : ∀ j, ∃ z : ℤ, (univ.val.map e).esymm j = z := by
    intro j
    have : univ.val.map e = R.map (fun x => (a : ℂ) * x) := by
      rw [← hα, Multiset.map_map]; rfl
    rw [this]
    exact esymm_roots_int q j
  have hpow : ∀ j, ∃ z : ℤ, ∑ S : Finset (Fin m), ((a : ℂ) * β S) ^ j = z := by
    intro j
    obtain ⟨z, hz⟩ := sym_int e he (Psi m j) (Psi_symm m j)
    refine ⟨z, ?_⟩
    rw [← hz, aeval_Psi]
    simp only [e, β, Finset.mul_sum]
  choose zp hzp using hpow
  have hNZpow : ∀ j, ∑ S ∈ NZ, ((a : ℂ) * β S) ^ j = (zp j : ℂ) - (k : ℂ) * 0 ^ j := by
    intro j
    have hZsum : ∑ S ∈ Z, ((a : ℂ) * β S) ^ j = (k : ℂ) * 0 ^ j := by
      rw [Finset.sum_congr rfl (fun S hS => by rw [(mem_filter.mp hS).2, mul_zero])]
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 := Finset.sum_filter_add_sum_filter_not univ (fun S => β S = 0)
      (fun S => ((a : ℂ) * β S) ^ j)
    rw [hzp j] at h2
    linear_combination h2 - hZsum
  set A : ℝ := |(a : ℝ)| ^ f.natDegree * |c| with hA
  have hA0 : 0 ≤ A := by positivity
  have ha0 : (0 : ℝ) < |(a : ℝ)| := by
    rw [abs_pos]; exact_mod_cast ha
  set K : ℝ := |(a : ℝ)| * 2 ^ m * (A + 1) with hK
  have hK0 : 0 < K := by positivity
  have hlim := FloorSemiring.tendsto_pow_div_factorial_atTop A
  have hev : ∀ᶠ n in Filter.atTop, A ^ n / (Nat.factorial n : ℝ) < 1 / K :=
    (tendsto_order.1 hlim).2 _ (by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨p, hpge, hp⟩ :=
    Nat.exists_infinite_primes (N + 1 + (f.eval 0).natAbs + a.natAbs + 2 ^ m + 1)
  have hpf : p > (f.eval 0).natAbs := by omega
  obtain ⟨np, hnp, g, hgdeg, hgb⟩ := hc p hpf hp
  set D := p * f.natDegree + 1 with hD
  have hgD : g.natDegree < D := by omega
  have hbS : ∀ S ∈ NZ, ‖(np : ℂ) * exp (β S) - (p : ℂ) * aeval (β S) g‖ ≤
      c ^ p / ((p - 1).factorial : ℝ) := by
    intro S hS
    have := hgb (hfroot S hS)
    simpa only [zsmul_eq_mul, nsmul_eq_mul] using this
  have hgsum : (a : ℂ) ^ D * ∑ S ∈ NZ, aeval (β S) g =
      ∑ j ∈ range D, (g.coeff j : ℂ) * (a : ℂ) ^ (D - j) * ∑ S ∈ NZ, ((a : ℂ) * β S) ^ j := by
    simp_rw [aeval_eq_sum_range' hgD, zsmul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro S _
    have hjD : j ≤ D := (Finset.mem_range.mp hj).le
    rw [mul_pow, ← pow_sub_mul_pow (a : ℂ) hjD]
    ring
  set Y : ℤ := ∑ j ∈ range D, g.coeff j * a ^ (D - j) * (zp j - (k : ℤ) * 0 ^ j) with hYdef
  have hY : (a : ℂ) ^ D * ∑ S ∈ NZ, aeval (β S) g = (Y : ℂ) := by
    rw [hgsum]
    simp_rw [hNZpow]
    rw [hYdef]
    push_cast
    rfl
  set W : ℤ := a ^ D * np * k + p * Y with hWdef
  have hs : ∑ S ∈ NZ, exp (β S) = -(k : ℂ) := by linear_combination hsplit
  have hW : (W : ℂ) = -((a : ℂ) ^ D *
      ∑ S ∈ NZ, ((np : ℂ) * exp (β S) - (p : ℂ) * aeval (β S) g)) := by
    rw [hWdef]
    push_cast
    rw [← hY, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs]
    ring
  have hW0 : W ≠ 0 := by
    intro hW0
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hdvd : (p : ℤ) ∣ a ^ D * np * k := by
      have : a ^ D * np * k = W - p * Y := by rw [hWdef]; ring
      rw [this, hW0, zero_sub, dvd_neg]; exact dvd_mul_right _ _
    rcases hpZ.dvd_or_dvd hdvd with h | h
    · rcases hpZ.dvd_or_dvd h with h | h
      · have h1 := hpZ.dvd_of_dvd_pow h
        have h2 := Int.natAbs_dvd_natAbs.mpr h1
        rw [Int.natAbs_natCast] at h2
        have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h2
        omega
      · exact hnp h
    · have h1 : p ∣ k := Int.natCast_dvd_natCast.mp h
      have := Nat.le_of_dvd hk1 h1
      omega
  have hW1 : (1 : ℝ) ≤ ‖(W : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have : (1 : ℤ) ≤ |W| := Int.one_le_abs hW0
    exact_mod_cast this
  set T : ℝ := A ^ (p - 1) / ((p - 1).factorial : ℝ) with hT
  have hT0 : 0 ≤ T := by positivity
  have hTlt : T < 1 / K := hN (p - 1) (by omega)
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hle : ‖(W : ℂ)‖ ≤ |(a : ℝ)| * 2 ^ m * A * T := by
    rw [hW, norm_neg, norm_mul, norm_pow, Complex.norm_intCast]
    have hsum : ‖∑ S ∈ NZ, ((np : ℂ) * exp (β S) - (p : ℂ) * aeval (β S) g)‖ ≤
        2 ^ m * (|c| ^ p / ((p - 1).factorial : ℝ)) := by
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ S ∈ NZ, ‖(np : ℂ) * exp (β S) - (p : ℂ) * aeval (β S) g‖ ≤
          |c| ^ p / ((p - 1).factorial : ℝ) := by
        intro S hS
        refine (hbS S hS).trans ?_
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (le_abs_self (c ^ p)).trans (abs_pow c p).le
      refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
      rw [nsmul_eq_mul]
      gcongr
      exact_mod_cast hNZc
    calc |(a : ℝ)| ^ D * ‖∑ S ∈ NZ, ((np : ℂ) * exp (β S) - (p : ℂ) * aeval (β S) g)‖
        ≤ |(a : ℝ)| ^ D * (2 ^ m * (|c| ^ p / ((p - 1).factorial : ℝ))) := by gcongr
      _ = |(a : ℝ)| * 2 ^ m * A * T := by
        have e1 : |(a : ℝ)| ^ D = |(a : ℝ)| * (|(a : ℝ)| ^ f.natDegree) ^ p := by
          rw [hD, pow_succ, pow_mul]; ring
        have e2 : A * T = (|(a : ℝ)| ^ f.natDegree) ^ p * |c| ^ p / ((p - 1).factorial : ℝ) := by
          rw [hT, ← mul_div_assoc, mul_pow_sub_one (by omega) A, hA, mul_pow]
        rw [e1, show |(a : ℝ)| * 2 ^ m * A * T = |(a : ℝ)| * 2 ^ m * (A * T) by ring, e2]
        ring
  have hlt : |(a : ℝ)| * 2 ^ m * A * T < 1 :=
    key_bound (by positivity) hA0 hT0 hK hTlt hK0
  exact lt_irrefl _ (hW1.trans_lt (hle.trans_lt hlt))

end OMA.P344265

theorem OMA.solution : OMA.R_mo_344265_R1.H1 := OMA.P344265.pi_transcendental

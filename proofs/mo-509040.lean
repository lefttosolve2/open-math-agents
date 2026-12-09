import OMAStatements.S_mo_509040

/-!
# Disproof of MathOverflow 509040

For every positive integer `m`, neither statement (1) nor statement (2) survives the Lefschetz
Principle:
* Over `AlgebraicClosure ℚ`, every subgroup `G` of `PΓL_{m+1}(k)` acting freely on `PG(m, k)`
  has cardinality `|G| ≤ 2 < 3` (in particular `< 4`), and no subgroup acts sharply transitively.
* Over a countably constructed algebraically closed field `K` of characteristic `0` obtained by an
  iterated Bass-Serre free-group extension adjoining algebraically independent generic matrix
  entries and closing algebraically at each step, `PΓL_{m+1}(K)` contains a countably infinite
  free subgroup acting sharply transitively (hence also freely, with infinite cardinality
  exceeding every `C : ℕ`) on the points of `PG(m, K)`.
-/

namespace Mo509040PartA

open OMA.S_mo_509040 Polynomial

/-! ### Section 1: Artin-Schreier restriction on torsion automorphisms in `ACF_0` -/

lemma exists_pow_eq (K : Type*) [Field K] [IsAlgClosed K] {n : ℕ} (hn : 0 < n) (b : K) :
    ∃ a : K, a ^ n = b := by
  by_cases hb : b = 0
  · exact ⟨0, by rw [hb, zero_pow hn.ne']⟩
  · obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero K (X ^ n - C b : K[X])
      (by rw [degree_X_pow_sub_C hn b]; exact Nat.cast_ne_zero.mpr hn.ne')
    have h : a ^ n - b = 0 := by simpa using ha
    exact ⟨a, sub_eq_zero.mp h⟩

lemma exists_sq_eq_neg_one (K : Type*) [Field K] [IsAlgClosed K] :
    ∃ I : K, I ^ 2 = -1 :=
  exists_pow_eq K (by norm_num : 0 < 2) (-1)

lemma aut_mul_apply {K : Type*} [Field K] (σ τ : K ≃+* K) (x : K) :
    (σ * τ) x = σ (τ x) := rfl

lemma aut_one_apply {K : Type*} [Field K] (x : K) :
    (1 : K ≃+* K) x = x := rfl

lemma aut_pow_apply {K : Type*} [Field K] (σ : K ≃+* K) (n : ℕ) (x : K) :
    (σ ^ n) x = (σ : K → K)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', aut_mul_apply, ih, Function.iterate_succ_apply']

lemma aut_pow_succ_apply {K : Type*} [Field K] (σ : K ≃+* K) (n : ℕ) (x : K) :
    (σ ^ (n + 1)) x = σ ((σ ^ n) x) := by
  rw [pow_succ', aut_mul_apply]

lemma invol_map_i {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {σ : K ≃+* K} (h2 : σ ^ 2 = 1) (h1 : σ ≠ 1) {I : K} (hI : I ^ 2 = -1) :
    σ I = -I := by
  have hsq : (σ I) ^ 2 = I ^ 2 := by rw [← map_pow, hI, map_neg, map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hfix | hneg
  · exfalso
    have hex : ∃ a : K, σ a ≠ a := by
      by_contra hall
      apply h1
      ext a
      exact Classical.not_not.mp fun hna => hall ⟨a, hna⟩
    obtain ⟨a, ha⟩ := hex
    set b : K := a - σ a
    have hb0 : b ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
    have hσσ : ∀ x : K, σ (σ x) = x := fun x => by
      have := DFunLike.congr_fun h2 x
      rwa [sq, aut_mul_apply, aut_one_apply] at this
    have hσb : σ b = -b := by simp only [b, map_sub, hσσ, neg_sub]
    obtain ⟨c, hc⟩ := exists_pow_eq K (by norm_num : 0 < 2) b
    have hc0 : c ≠ 0 := fun h0 => hb0 (by rw [← hc, h0, sq, zero_mul])
    have hratio : (σ c / c) ^ 2 = I ^ 2 := by
      rw [div_pow, ← map_pow, hc, hσb, neg_div_self hb0, hI]
    obtain ⟨ε, hε2, hσε, hσc⟩ : ∃ ε : K, ε ^ 2 = -1 ∧ σ ε = ε ∧ σ c = ε * c := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hratio with h | h
      · exact ⟨I, hI, hfix, (div_eq_iff hc0).mp h⟩
      · exact ⟨-I, by rw [neg_sq, hI], by rw [map_neg, hfix], (div_eq_iff hc0).mp h⟩
    have hcc : c = -c := by
      calc c = σ (σ c) := (hσσ c).symm
        _ = σ (ε * c) := by rw [hσc]
        _ = σ ε * σ c := map_mul σ ε c
        _ = ε * (ε * c) := by rw [hσε, hσc]
        _ = ε ^ 2 * c := by ring
        _ = -c := by rw [hε2, neg_one_mul]
    have h2c : (2 : K) * c = 0 := by linear_combination hcc
    exact (mul_eq_zero.mp h2c).elim two_ne_zero hc0
  · exact hneg

lemma no_order_four {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (τ : K ≃+* K) : orderOf τ ≠ 4 := by
  intro h4
  obtain ⟨I, hI⟩ := exists_sq_eq_neg_one K
  set σ : K ≃+* K := τ ^ 2
  have hσ2 : σ ^ 2 = 1 := by
    change (τ ^ 2) ^ 2 = 1
    rw [← pow_mul, show 2 * 2 = orderOf τ from h4.symm, pow_orderOf_eq_one]
  have hσ1 : σ ≠ 1 := fun h => by
    have hdvd : 4 ∣ 2 := h4 ▸ orderOf_dvd_of_pow_eq_one h
    omega
  have hneg : σ I = -I := invol_map_i hσ2 hσ1 hI
  have hτsq : (τ I) ^ 2 = I ^ 2 := by rw [← map_pow, hI, map_neg, map_one]
  have hpos : σ I = I := by
    change τ (τ I) = I
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hτsq with h | h
    · rw [h, h]
    · rw [h, map_neg, h, neg_neg]
  have h2I : (2 : K) * I = 0 := by linear_combination hpos.symm.trans hneg
  have hI0 : I = 0 := (mul_eq_zero.mp h2I).resolve_left two_ne_zero
  rw [hI0] at hI
  norm_num at hI

lemma exists_eigenvector_odd_prime_aut {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (τ : K ≃+* K) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hord : orderOf τ = p) :
    ∃ ζ β : K, IsPrimitiveRoot ζ p ∧ τ ζ = ζ ∧ β ≠ 0 ∧ τ β = ζ * β := by
  have hp_pos : 0 < p := hp.pos
  have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  have htot_pos : 0 < Nat.totient p := by rw [Nat.totient_prime hp]; omega
  have hdeg_ne : (Polynomial.cyclotomic p K).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic]
    exact ne_of_gt (WithBot.coe_pos.mpr htot_pos)
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p K) hdeg_ne
  have : NeZero (p : K) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζprim : IsPrimitiveRoot ζ p :=
    (Polynomial.isRoot_cyclotomic_iff (n := p) (R := K)).mp hζ
  have hτζ_pow : (τ ζ) ^ p = 1 := by rw [← map_pow, hζprim.pow_eq_one, map_one]
  obtain ⟨r, hr, hτζ⟩ : ∃ r < p, ζ ^ r = τ ζ := hζprim.eq_pow_of_pow_eq_one hτζ_pow
  have hτm_ζ : ∀ m : ℕ, (τ ^ m) ζ = ζ ^ (r ^ m) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [aut_pow_succ_apply, ih, map_pow, ← hτζ, ← pow_mul, pow_succ']
  have hrp : ζ ^ (r ^ p) = ζ ^ 1 := by
    rw [pow_one, ← hτm_ζ p, ← hord, pow_orderOf_eq_one, aut_one_apply]
  have hmod1 : r ^ p ≡ 1 [MOD p] := by
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · exfalso; rw [zero_pow hp.ne_zero, pow_one, pow_zero] at hrp
      exact hζprim.ne_one hp.one_lt hrp.symm
    · have hrp_pos : 1 ≤ r ^ p := Nat.one_le_pow p r hrpos
      have heq : ζ ^ (r ^ p - 1) = 1 := by
        apply mul_right_cancel₀ (hζprim.ne_zero hp.ne_zero)
        rw [one_mul, ← pow_succ, Nat.sub_add_cancel hrp_pos, hrp, pow_one]
      exact ((Nat.modEq_iff_dvd' hrp_pos).mpr
        (hζprim.dvd_of_pow_eq_one (r ^ p - 1) heq)).symm
  have hmod2 : r ^ p ≡ r [MOD p] := by
    have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.pow_card]
  have hr1 : r = 1 := by
    have hm : r ≡ 1 [MOD p] := hmod2.symm.trans hmod1
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hp.one_lt] at hm
  have hfixζ : τ ζ = ζ := by rw [← hτζ, hr1, pow_one]
  have hζ0 : ζ ≠ 0 := hζprim.ne_zero hp.ne_zero
  -- Direct Vandermonde/Dedekind check for distinct powers of τ
  obtain ⟨a, ha⟩ : ∃ a : K, ∑ j ∈ Finset.range p, (ζ⁻¹) ^ j * (τ ^ j) a ≠ 0 := by
    have hli := linearIndependent_monoidHom K K
    let f : Fin p → (K →* K) := fun j => (τ ^ (j : ℕ)).toRingHom.toMonoidHom
    have hfinj : Function.Injective f := fun i j hij => by
      have heq : τ ^ (i : ℕ) = τ ^ (j : ℕ) := RingEquiv.ext (fun x => DFunLike.congr_fun hij x)
      have hmod : (i : ℕ) ≡ (j : ℕ) [MOD p] := by
        have hm := pow_eq_pow_iff_modEq.mp heq; rwa [hord] at hm
      rw [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
      exact Fin.ext hmod
    have hli' : LinearIndependent K (fun j : Fin p => (f j : K → K)) := hli.comp f hfinj
    by_contra hall
    have hzero : ∑ j : Fin p, ((ζ⁻¹) ^ (j : ℕ)) • (f j : K → K) = 0 := by
      ext a
      rw [Finset.sum_apply, Pi.zero_apply]
      have hsum_eq : ∑ j ∈ Finset.range p, ζ⁻¹ ^ j * (τ ^ j) a =
          ∑ j : Fin p, ((ζ⁻¹) ^ (j : ℕ) • (f j : K → K)) a :=
        (Fin.sum_univ_eq_sum_range (fun j : ℕ => ζ⁻¹ ^ j * (τ ^ j) a) p).symm
      rw [← hsum_eq]
      exact Classical.not_not.mp fun hne => hall ⟨a, hne⟩
    have h0 := Fintype.linearIndependent_iff.mp hli' (fun j : Fin p => (ζ⁻¹) ^ (j : ℕ)) hzero
      ⟨0, hp_pos⟩
    exact one_ne_zero (by rwa [pow_zero] at h0)
  refine ⟨ζ, ∑ j ∈ Finset.range p, (ζ⁻¹) ^ j * (τ ^ j) a, hζprim, hfixζ, ha, ?_⟩
  set β : K := ∑ j ∈ Finset.range p, (ζ⁻¹) ^ j * (τ ^ j) a
  have hfixζi : τ ζ⁻¹ = ζ⁻¹ := by rw [map_inv₀, hfixζ]
  have h1 : τ β = ∑ j ∈ Finset.range p, (ζ⁻¹) ^ j * (τ ^ (j + 1)) a := by
    simp only [β, map_sum, map_mul, map_pow, hfixζi, aut_pow_succ_apply]
  have h2 : ζ * β = ∑ j ∈ Finset.range p, ζ * ((ζ⁻¹) ^ j * (τ ^ j) a) := by
    simp only [β, Finset.mul_sum]
  rw [h1, h2]
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hτp : (τ ^ (q + 1)) a = a := by
    rw [show q + 1 = orderOf τ from hord.symm, pow_orderOf_eq_one, aut_one_apply]
  have hlast : (ζ⁻¹) ^ q * (τ ^ (q + 1)) a = ζ * ((ζ⁻¹) ^ 0 * (τ ^ 0) a) := by
    rw [hτp, pow_zero, one_mul, pow_zero, aut_one_apply]
    congr 1
    apply mul_left_cancel₀ (pow_ne_zero q hζ0)
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero q hζ0), ← pow_succ, hζprim.pow_eq_one]
  rw [hlast]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc]
  congr 1
  rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hζ0, one_mul]

lemma no_odd_prime_order {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (τ : K ≃+* K) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : orderOf τ ≠ p := by
  intro hord
  obtain ⟨ζ, β, hζprim, hfixζ, hβ_ne, hτβ⟩ := exists_eigenvector_odd_prime_aut τ hp hp2 hord
  have hζ0 : ζ ≠ 0 := hζprim.ne_zero hp.ne_zero
  obtain ⟨γ, hγ⟩ := exists_pow_eq K hp.pos β
  have hγ0 : γ ≠ 0 := fun h0 => hβ_ne (by rw [← hγ, h0, zero_pow hp.ne_zero])
  set ξ : K := τ γ / γ
  have hξp : ξ ^ p = ζ := by rw [div_pow, ← map_pow, hγ, hτβ, mul_div_cancel_right₀ _ hβ_ne]
  have hξ0 : ξ ≠ 0 := fun h0 => hζ0 (by rw [← hξp, h0, zero_pow hp.ne_zero])
  have hτγ : τ γ = ξ * γ := by simp [ξ, div_mul_cancel₀ _ hγ0]
  set η : K := τ ξ / ξ
  have hηp : η ^ p = 1 := by rw [div_pow, ← map_pow, hξp, hfixζ, div_self hζ0]
  have : NeZero p := ⟨hp.ne_zero⟩
  have hτη : τ η = η := by
    obtain ⟨s, _, hs⟩ := hζprim.eq_pow_of_pow_eq_one hηp
    rw [← hs, map_pow, hfixζ]
  have hτξ : τ ξ = η * ξ := by simp [η, div_mul_cancel₀ _ hξ0]
  have hτm_γ : ∀ m : ℕ, (τ ^ m) γ = η ^ (m * (m - 1) / 2) * ξ ^ m * γ := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [aut_pow_succ_apply, ih, map_mul, map_mul, map_pow, map_pow, hτη, hτξ, hτγ, mul_pow]
      have htri : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
        rcases m with _ | k
        · simp
        · obtain ⟨t, ht⟩ := (Nat.even_mul_pred_self (k + 1)).two_dvd
          simp only [Nat.add_sub_cancel] at ht ⊢
          have h1 : (k + 1) * k / 2 = t := by omega
          have h2 : (k + 1 + 1) * (k + 1) = 2 * (t + (k + 1)) := by
            calc (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
              _ = 2 * t + 2 * (k + 1) := by rw [ht]
              _ = 2 * (t + (k + 1)) := by ring
          rw [h1, h2, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      simp only [Nat.add_sub_cancel, ← htri, pow_add, pow_succ]
      ring
  have hdvd_tri : p ∣ p * (p - 1) / 2 := by
    obtain ⟨t, ht⟩ : 2 ∣ p - 1 := by
      obtain ⟨s, hs⟩ := hp.odd_of_ne_two hp2
      exact ⟨s, by omega⟩
    have heq : p * (p - 1) / 2 = p * t := by
      rw [ht, ← mul_assoc, mul_comm p 2, mul_assoc,
        Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    exact ⟨t, heq⟩
  have hη_tri : η ^ (p * (p - 1) / 2) = 1 := by
    obtain ⟨t, ht⟩ := hdvd_tri
    rw [ht, pow_mul, hηp, one_pow]
  have hγ_eq : γ = ζ * γ := by
    have := hτm_γ p
    have hτp : (τ ^ p) γ = γ := by rw [← hord, pow_orderOf_eq_one, aut_one_apply]
    rwa [hτp, hη_tri, one_mul, hξp] at this
  have hζ1 : ζ = 1 := mul_right_cancel₀ hγ0 (hγ_eq.symm.trans (one_mul γ).symm)
  exact hζprim.ne_one hp.one_lt hζ1

lemma orderOf_pow_mul_left {G : Type*} [Group G] (g : G) {a b : ℕ}
    (hb : 0 < b) (h : orderOf g = a * b) : orderOf (g ^ b) = a := by
  rw [orderOf_pow' g hb.ne', h, mul_comm a b, Nat.gcd_mul_right_left,
    Nat.mul_div_cancel_left a hb]

lemma orderOf_dvd_two_of_isOfFinOrder {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {τ : K ≃+* K} (hfin : IsOfFinOrder τ) : τ ^ 2 = 1 := by
  set n := orderOf τ
  have hn_pos : 0 < n := hfin.orderOf_pos
  have hn_le : n ∣ 2 := by
    by_cases hn1 : n = 1
    · rw [hn1]; exact one_dvd 2
    · obtain ⟨p, hp, d, hd⟩ := Nat.exists_prime_and_dvd hn1
      have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hd; omega
      have hord_p : orderOf (τ ^ d) = p := orderOf_pow_mul_left τ hd_pos hd
      have hp2 : p = 2 := Classical.not_not.mp fun hne =>
        no_odd_prime_order (τ ^ d) hp hne hord_p
      subst hp2
      by_cases hd1 : d = 1
      · rw [hd, hd1, mul_one]
      · obtain ⟨q, hq, e, he⟩ := Nat.exists_prime_and_dvd hd1
        have he_pos : 0 < e := Nat.pos_of_ne_zero fun h0 => by simp [h0] at he; omega
        by_cases hq2 : q = 2
        · subst hq2
          have hord_4 : orderOf (τ ^ e) = 4 :=
            orderOf_pow_mul_left τ he_pos (by linarith)
          exact absurd hord_4 (no_order_four (τ ^ e))
        · have hord_q : orderOf (τ ^ (2 * e)) = q :=
            orderOf_pow_mul_left τ (by omega) (by linarith)
          exact absurd hord_q (no_odd_prime_order (τ ^ (2 * e)) hq hq2)
  obtain ⟨t, ht⟩ := hn_le
  rw [ht, pow_mul, show τ ^ n = 1 from pow_orderOf_eq_one τ, one_pow]

lemma subsingleton_or_card_le_two_of_periodic {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (H : Subgroup (K ≃+* K)) (hper : ∀ τ ∈ H, IsOfFinOrder τ) :
    ∀ τ₁ ∈ H, ∀ τ₂ ∈ H, τ₁ ≠ 1 → τ₂ ≠ 1 → τ₁ = τ₂ := by
  intro τ₁ h₁ τ₂ h₂ hne₁ hne₂
  obtain ⟨I, hI⟩ := exists_sq_eq_neg_one K
  have hi₁ : τ₁ I = -I := invol_map_i (orderOf_dvd_two_of_isOfFinOrder (hper τ₁ h₁)) hne₁ hI
  have hi₂ : τ₂ I = -I := invol_map_i (orderOf_dvd_two_of_isOfFinOrder (hper τ₂ h₂)) hne₂ hI
  have hprod_mem : τ₁ * τ₂ ∈ H := H.mul_mem h₁ h₂
  have hprod_eq : τ₁ * τ₂ = 1 := by
    by_contra hne
    have hneg : (τ₁ * τ₂) I = -I :=
      invol_map_i (orderOf_dvd_two_of_isOfFinOrder (hper _ hprod_mem)) hne hI
    have hpos : (τ₁ * τ₂) I = I := by
      rw [aut_mul_apply, hi₂, map_neg, hi₁, neg_neg]
    have h2I : (2 : K) * I = 0 := by linear_combination hpos.symm.trans hneg
    have hI0 : I = 0 := (mul_eq_zero.mp h2I).resolve_left two_ne_zero
    rw [hI0] at hI; norm_num at hI
  have hτ₂_inv : τ₂⁻¹ = τ₂ :=
    inv_eq_of_mul_eq_one_right (by simpa [sq] using orderOf_dvd_two_of_isOfFinOrder (hper τ₂ h₂))
  rw [eq_inv_of_mul_eq_one_left hprod_eq, hτ₂_inv]

/-! ### Section 2: Free subgroups of `PΓL_{m+1}(Q̄)` have cardinality `< 3` -/

lemma semilinear_aut_unique {m : ℕ} (hm : 0 < m) {K : Type*} [Field K]
    {g : Equiv.Perm (PG m K)}
    {σ₁ σ₂ : K ≃+* K} {f₁ f₂ : (Fin (m + 1) → K) ≃+ (Fin (m + 1) → K)}
    (hs₁ : ∀ c v, f₁ (c • v) = σ₁ c • f₁ v)
    (h₁ : ∀ v (hv : v ≠ 0), g (Projectivization.mk K v hv) =
      Projectivization.mk K (f₁ v) (fun h => hv (f₁.injective (h.trans f₁.map_zero.symm))))
    (hs₂ : ∀ c v, f₂ (c • v) = σ₂ c • f₂ v)
    (h₂ : ∀ v (hv : v ≠ 0), g (Projectivization.mk K v hv) =
      Projectivization.mk K (f₂ v) (fun h => hv (f₂.injective (h.trans f₂.map_zero.symm)))) :
    σ₁ = σ₂ := by
  have collin : ∀ v : Fin (m + 1) → K, v ≠ 0 → ∃ u : Kˣ, u • f₂ v = f₁ v := fun v hv => by
    have heq := (h₁ v hv).symm.trans (h₂ v hv)
    exact (Projectivization.mk_eq_mk_iff K _ _ _ _).mp heq
  let i0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
  let i1 : Fin (m + 1) := ⟨1, Nat.succ_lt_succ hm⟩
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
  let e0 : Fin (m + 1) → K := Pi.single i0 (1 : K)
  let e1 : Fin (m + 1) → K := Pi.single i1 (1 : K)
  have he0 : e0 ≠ 0 := fun h => one_ne_zero (by
    have := congrFun h i0; dsimp only [e0] at this; rwa [Pi.single_eq_same] at this)
  have he1 : e1 ≠ 0 := fun h => one_ne_zero (by
    have := congrFun h i1; dsimp only [e1] at this; rwa [Pi.single_eq_same] at this)
  have hlin_ind : ∀ a b : K, a • f₂ e0 + b • f₂ e1 = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hpre : f₂ ((σ₂.symm a) • e0 + (σ₂.symm b) • e1) = 0 := by
      rw [map_add, hs₂, hs₂, σ₂.apply_symm_apply, σ₂.apply_symm_apply, hab]
    have hzero := f₂.injective (hpre.trans f₂.map_zero.symm)
    have ha0 : σ₂.symm a = 0 := by simpa [e0, e1, h01] using congrFun hzero i0
    have hb0 : σ₂.symm b = 0 := by simpa [e0, e1, h01.symm] using congrFun hzero i1
    exact ⟨by simpa using congrArg σ₂ ha0, by simpa using congrArg σ₂ hb0⟩
  obtain ⟨u0, hu0⟩ := collin e0 he0
  obtain ⟨u1, hu1⟩ := collin e1 he1
  have he01 : e0 + e1 ≠ 0 := fun h => one_ne_zero (by
    have := congrFun h i0
    simp only [e0, e1, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01,
      add_zero, Pi.zero_apply] at this
    exact this)
  obtain ⟨u01, hu01⟩ := collin (e0 + e1) he01
  have hu_eq : u0 = u1 := by
    have h : ((u01 : K) - (u0 : K)) • f₂ e0 + ((u01 : K) - (u1 : K)) • f₂ e1 = 0 := by
      have : (u01 : K) • (f₂ e0 + f₂ e1) = (u0 : K) • f₂ e0 + (u1 : K) • f₂ e1 := by
        calc (u01 : K) • (f₂ e0 + f₂ e1) = u01 • f₂ (e0 + e1) := by rw [map_add]; rfl
          _ = f₁ (e0 + e1) := hu01
          _ = f₁ e0 + f₁ e1 := map_add f₁ e0 e1
          _ = (u0 : K) • f₂ e0 + (u1 : K) • f₂ e1 := by rw [← hu0, ← hu1]; rfl
      rw [sub_smul, sub_smul, smul_add] at *
      abel_nf at *
      linear_combination this
    obtain ⟨h0', h1'⟩ := hlin_ind _ _ h
    exact Units.ext ((sub_eq_zero.mp h0').symm.trans (sub_eq_zero.mp h1'))
  ext c
  by_cases hc : c = 0
  · simp [hc]
  · have hec : e0 + c • e1 ≠ 0 := fun h => one_ne_zero (by
      have := congrFun h i0
      simp only [e0, e1, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne h01, smul_zero, add_zero, Pi.zero_apply] at this
      exact this)
    obtain ⟨uc, huc⟩ := collin (e0 + c • e1) hec
    have hrel : (uc : K) • f₂ e0 + ((uc : K) * σ₂ c) • f₂ e1 =
        (u0 : K) • f₂ e0 + (σ₁ c * (u0 : K)) • f₂ e1 := by
      have hL : u0 • f₂ e0 = f₁ e0 := hu0
      have hR : u0 • f₂ e1 = f₁ e1 := hu_eq ▸ hu1
      calc (uc : K) • f₂ e0 + ((uc : K) * σ₂ c) • f₂ e1
          = uc • f₂ (e0 + c • e1) := by rw [map_add, hs₂, smul_add, mul_smul]; rfl
        _ = f₁ (e0 + c • e1) := huc
        _ = f₁ e0 + σ₁ c • f₁ e1 := by rw [map_add, hs₁]
        _ = (u0 : K) • f₂ e0 + (σ₁ c * (u0 : K)) • f₂ e1 := by
            rw [← hL, ← hR, mul_smul]; rfl
    have hdiff : ((uc : K) - (u0 : K)) • f₂ e0 +
        ((uc : K) * σ₂ c - σ₁ c * (u0 : K)) • f₂ e1 = 0 := by
      rw [sub_smul, sub_smul]
      calc (uc : K) • f₂ e0 - (u0 : K) • f₂ e0 +
            (((uc : K) * σ₂ c) • f₂ e1 - (σ₁ c * (u0 : K)) • f₂ e1)
          = ((uc : K) • f₂ e0 + ((uc : K) * σ₂ c) • f₂ e1) -
            ((u0 : K) • f₂ e0 + (σ₁ c * (u0 : K)) • f₂ e1) := by abel
        _ = 0 := sub_eq_zero.mpr hrel
    obtain ⟨huc0, hcc⟩ := hlin_ind _ _ hdiff
    have huc_eq : (uc : K) = (u0 : K) := sub_eq_zero.mp huc0
    have hmul : (u0 : K) * σ₂ c = σ₁ c * (u0 : K) := by
      have := sub_eq_zero.mp hcc; rwa [huc_eq] at this
    exact (mul_right_cancel₀ u0.ne_zero ((mul_comm (σ₂ c) (u0 : K)).trans hmul)).symm

noncomputable def autProj {m : ℕ} (hm : 0 < m) (K : Type*) [Field K] :
    PGammaL m K →* (K ≃+* K) where
  toFun g := g.2.choose
  map_one' := by
    have h := (1 : PGammaL m K).2
    obtain ⟨f, hs, hg⟩ := h.choose_spec
    exact semilinear_aut_unique hm hs hg (σ₂ := RingEquiv.refl K)
      (f₂ := AddEquiv.refl _) (fun _ _ => rfl) (fun _ _ => rfl)
  map_mul' g₁ g₂ := by
    obtain ⟨f₁, hs₁, hg₁⟩ := g₁.2.choose_spec
    obtain ⟨f₂, hs₂, hg₂⟩ := g₂.2.choose_spec
    obtain ⟨f₁₂, hs₁₂, hg₁₂⟩ := (g₁ * g₂).2.choose_spec
    refine semilinear_aut_unique hm hs₁₂ hg₁₂
      (σ₂ := g₂.2.choose.trans g₁.2.choose) (f₂ := f₂.trans f₁)
      (fun c v => (congrArg f₁ (hs₂ c v)).trans (hs₁ _ _))
      (fun v hv => (congrArg (g₁ : Equiv.Perm (PG m K)) (hg₂ v hv)).trans (hg₁ _ _))

lemma linear_has_fixed_point (m : ℕ) {K : Type*} [Field K] [IsAlgClosed K]
    (L : Module.End K (Fin (m + 1) → K)) :
    ∃ (c : K) (v : Fin (m + 1) → K), v ≠ 0 ∧ L v = c • v := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue L
  obtain ⟨v, hv_mem, hv_ne⟩ := hc.exists_hasEigenvector
  exact ⟨c, v, hv_ne, Module.End.mem_eigenspace_iff.mp hv_mem⟩

lemma autProj_injective_of_actsFreely {m : ℕ} (hm : 0 < m) {K : Type*} [Field K] [IsAlgClosed K]
    {G : Subgroup (PGammaL m K)} (hfree : ActsFreely G) :
    Function.Injective (fun g : G => autProj hm K g.1) := by
  have htriv : ∀ g : G, autProj hm K g.1 = 1 → g = 1 := by
    intro g h1
    by_contra hne
    obtain ⟨f, hs, hg⟩ := g.1.2.choose_spec
    have hσ : g.1.2.choose = RingEquiv.refl K := h1
    let L : Module.End K (Fin (m + 1) → K) :=
      { toFun := f
        map_add' := f.map_add
        map_smul' := fun c v => by simpa [hσ] using hs c v }
    obtain ⟨c, v, hv, hLv⟩ := linear_has_fixed_point m L
    have hfv : f v = c • v := hLv
    have hc0 : c ≠ 0 := fun hc => hv (f.injective (by rw [hfv, hc, zero_smul, map_zero]))
    have hfix : g • Projectivization.mk K v hv = Projectivization.mk K v hv := by
      change (g.1 : Equiv.Perm (PG m K)) (Projectivization.mk K v hv) = _
      rw [hg v hv, Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 c hc0, hfv.symm⟩
    exact hfree g hne _ hfix
  intro g₁ g₂ heq
  dsimp only at heq
  have h : autProj hm K (g₁ * g₂⁻¹).1 = 1 := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, heq, mul_inv_cancel]
  exact eq_of_mul_inv_eq_one (htriv _ h)

lemma algClosure_rat_exists_pow_fix (σ : AlgebraicClosure ℚ ≃+* AlgebraicClosure ℚ)
    (S : Finset (AlgebraicClosure ℚ)) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ S, (σ ^ N) x = x := by
  classical
  have hsingle : ∀ x : AlgebraicClosure ℚ, ∃ n : ℕ, 0 < n ∧ (σ ^ n) x = x := fun x => by
    have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instIsAlgClosure ℚ
    have halg : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral (R := ℚ) x
    set P : ℚ[X] := minpoly ℚ x
    have hP0 : P ≠ 0 := minpoly.ne_zero halg
    have hroot : ∀ m : ℕ, (σ ^ m) x ∈ (P.map (algebraMap ℚ (AlgebraicClosure ℚ))).roots :=
      fun m => by
        rw [Polynomial.mem_roots (Polynomial.map_ne_zero hP0), Polynomial.IsRoot,
          Polynomial.eval_map, ← Polynomial.aeval_def]
        have h0 : Polynomial.aeval x P = 0 := minpoly.aeval ℚ x
        have hmap : (σ ^ m) (Polynomial.aeval x P) = Polynomial.aeval ((σ ^ m) x) P := by
          simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum, map_mul,
            map_pow, Algebra.algebraMap_eq_smul_one]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          rw [Rat.smul_one_eq_cast, map_ratCast]
        rw [← hmap, h0, map_zero]
    let R : Finset (AlgebraicClosure ℚ) :=
      (P.map (algebraMap ℚ (AlgebraicClosure ℚ))).roots.toFinset
    have hmem : ∀ m : ℕ, (σ ^ m) x ∈ R := fun m => Multiset.mem_toFinset.mpr (hroot m)
    obtain ⟨i, j, hij, heq⟩ :
        ∃ i j : Fin (R.card + 1), i ≠ j ∧ (σ ^ (i : ℕ)) x = (σ ^ (j : ℕ)) x := by
      by_contra hno
      have hinj : Function.Injective (fun i : Fin (R.card + 1) =>
          (⟨(σ ^ (i : ℕ)) x, hmem i⟩ : R)) := fun i j h => by
        by_contra hne
        exact hno ⟨i, j, hne, congrArg Subtype.val h⟩
      have hcard := Fintype.card_le_of_injective _ hinj
      simp at hcard
    wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
    · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hij.symm))
    refine ⟨(j : ℕ) - (i : ℕ), Nat.sub_pos_of_lt hlt, ?_⟩
    have hsplit : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) := (Nat.add_sub_cancel' hlt.le).symm
    have : (σ ^ (i : ℕ)) ((σ ^ ((j : ℕ) - (i : ℕ))) x) = (σ ^ (i : ℕ)) x := by
      rw [← aut_mul_apply, ← pow_add, ← hsplit, heq]
    exact (σ ^ (i : ℕ)).injective this
  induction S using Finset.cons_induction with
  | empty => exact ⟨1, Nat.one_pos, by simp⟩
  | cons a s has ih =>
    obtain ⟨N₁, hN₁, hfix₁⟩ := ih
    obtain ⟨N₂, hN₂, hfix₂⟩ := hsingle a
    refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, ?_⟩
    have hpow_fix : ∀ {y : AlgebraicClosure ℚ} {d : ℕ},
        (σ ^ d) y = y → ∀ t : ℕ, (σ ^ (d * t)) y = y := by
      intro y d hd t
      induction t with
      | zero => simp
      | succ t iht => rw [Nat.mul_succ, pow_add, aut_mul_apply, hd, iht]
    intro x hx
    rcases Finset.mem_cons.mp hx with rfl | hxs
    · rw [mul_comm]; exact hpow_fix hfix₂ N₁
    · exact hpow_fix (hfix₁ x hxs) N₂

lemma semilinear_iterate_fixed_matrix {m : ℕ} {K : Type*} [Field K]
    (σ : K ≃+* K) (f : (Fin (m + 1) → K) ≃+ (Fin (m + 1) → K))
    (hs : ∀ c v, f (c • v) = σ c • f v) (N : ℕ)
    (hfix : ∀ i j : Fin (m + 1), (σ ^ N) (f (Pi.single j 1) i) = f (Pi.single j 1) i) :
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      fun i j => (f : (Fin (m + 1) → K) → (Fin (m + 1) → K))^[N] (Pi.single j 1) i
    ∀ r : ℕ, ∀ v : Fin (m + 1) → K,
      (f : (Fin (m + 1) → K) → (Fin (m + 1) → K))^[N * r] v =
        (B ^ r).mulVec (fun j => (σ ^ (N * r)) (v j)) := by
  intro B
  -- First show f^[k] is (σ^k)-semilinear
  have hadd_iter : ∀ k x y, (f : _ → _)^[k] (x + y) = (f : _ → _)^[k] x + (f : _ → _)^[k] y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro x y; simp [Function.iterate_succ_apply', ih, map_add]
  have hsmul_iter : ∀ k (c : K) x, (f : _ → _)^[k] (c • x) = (σ ^ k) c • (f : _ → _)^[k] x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro c x
      rw [Function.iterate_succ_apply', ih, hs, aut_pow_succ_apply, Function.iterate_succ_apply']
  have hsum_iter : ∀ k (s : Finset (Fin (m + 1))) (w : Fin (m + 1) → Fin (m + 1) → K),
      (f : _ → _)^[k] (∑ j ∈ s, w j) = ∑ j ∈ s, (f : _ → _)^[k] (w j) := by
    intro k s w
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      have := hsmul_iter k 0 0
      rw [zero_smul, map_zero, zero_smul] at this; exact this
    | cons a s has ih => rw [Finset.sum_cons, hadd_iter, ih, Finset.sum_cons]
  have hmulVec_one : ∀ v : Fin (m + 1) → K,
      (f : _ → _)^[N] v = B.mulVec (fun j => (σ ^ N) (v j)) := fun v => by
    have hv : v = ∑ j : Fin (m + 1), v j • Pi.single j 1 := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [hsum_iter]
    ext i
    simp only [Finset.sum_apply, hsmul_iter, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, B, mul_comm]
  -- Show σ^N fixes every entry of B by induction on k ≤ N
  have hBfix : ∀ k (v : Fin (m + 1) → K),
      (∀ j, (σ ^ N) (v j) = v j) → ∀ i, (σ ^ N) ((f : _ → _)^[k] v i) = (f : _ → _)^[k] v i := by
    intro k
    induction k with
    | zero => intro v hv i; exact hv i
    | succ k ih =>
      intro v hv i
      rw [Function.iterate_succ_apply']
      set w := (f : _ → _)^[k] v
      have hw : w = ∑ j : Fin (m + 1), w j • Pi.single j 1 := by
        ext j; simp [Pi.single_apply]
      have hfw : f w i = ∑ j : Fin (m + 1), σ (w j) * f (Pi.single j 1) i := by
        conv_lhs => rw [hw]
        have := hsum_iter 1 Finset.univ (fun j => w j • Pi.single j 1)
        simp only [Function.iterate_one] at this
        rw [this, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hs, Pi.smul_apply, smul_eq_mul]
      rw [hfw, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hfix i j]
      congr 1
      have hcomm : (σ ^ N) (σ (w j)) = σ ((σ ^ N) (w j)) := by
        change (σ ^ N * σ) (w j) = (σ * σ ^ N) (w j)
        rw [← pow_succ, ← pow_succ']
      rw [hcomm, ih v hv j]
  have hB_entry : ∀ i j, (σ ^ N) (B i j) = B i j := fun i j =>
    hBfix N (Pi.single j 1) (fun l => by by_cases h : l = j <;> simp [h]) i
  intro r
  induction r with
  | zero => intro v; simp
  | succ r ih =>
    intro v
    have hnr : N * (r + 1) = N + N * r := by ring
    rw [hnr, Function.iterate_add_apply, ih, hmulVec_one]
    have hmap : (fun j => (σ ^ N) (((B ^ r).mulVec (fun l => (σ ^ (N * r)) (v l))) j)) =
        (B ^ r).mulVec (fun l => (σ ^ (N + N * r)) (v l)) := by
      have hBr_fix : ∀ t i j, (σ ^ N) ((B ^ t) i j) = (B ^ t) i j := fun t => by
        induction t with
        | zero => intro i j; by_cases h : i = j <;> simp [h]
        | succ t iht =>
          intro i j
          simp only [pow_succ, Matrix.mul_apply, map_sum, map_mul, iht, hB_entry]
      ext j
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hBr_fix r]
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      rw [pow_add, aut_mul_apply]
    rw [hmap, Matrix.mulVec_mulVec, ← pow_succ']

lemma algClosure_rat_free_isOfFinOrder {m : ℕ} {G : Subgroup (PGammaL m (AlgebraicClosure ℚ))}
    (hfree : ActsFreely G) (g : G) : IsOfFinOrder g := by
  classical
  obtain ⟨σ, f, hs, hg⟩ := g.1.2
  have hf0 : ∀ t, (f : _ → _)^[t] 0 = 0 := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih, map_zero]
  have hf_ne : ∀ t (v : Fin (m + 1) → AlgebraicClosure ℚ), v ≠ 0 → (f : _ → _)^[t] v ≠ 0 :=
    fun t v hv h0 => hv (f.injective.iterate t (h0.trans (hf0 t).symm))
  have hg_iter : ∀ t (v : Fin (m + 1) → AlgebraicClosure ℚ) (hv : v ≠ 0),
      (g ^ t) • Projectivization.mk (AlgebraicClosure ℚ) v hv =
        Projectivization.mk (AlgebraicClosure ℚ) ((f : _ → _)^[t] v) (hf_ne t v hv) := by
    intro t
    induction t with
    | zero => intro v hv; rfl
    | succ t ih =>
      intro v hv
      rw [pow_succ', mul_smul, ih v hv]
      change (g.1 : Equiv.Perm (PG m (AlgebraicClosure ℚ))) _ = _
      rw [hg]
      simp only [Function.iterate_succ_apply']
  let S₁ : Finset (AlgebraicClosure ℚ) := Finset.univ.biUnion fun i : Fin (m + 1) =>
    Finset.univ.image fun j : Fin (m + 1) => f (Pi.single j 1) i
  obtain ⟨N, hN, hfix₁⟩ := algClosure_rat_exists_pow_fix σ S₁
  have hfixA : ∀ i j : Fin (m + 1), (σ ^ N) (f (Pi.single j 1) i) = f (Pi.single j 1) i :=
    fun i j => hfix₁ _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) (AlgebraicClosure ℚ) :=
    fun i j => (f : _ → _)^[N] (Pi.single j 1) i
  have hiter := semilinear_iterate_fixed_matrix σ f hs N hfixA
  obtain ⟨c, v, hv, hBv⟩ := linear_has_fixed_point m (Matrix.toLin' B)
  have hBmul : B.mulVec v = c • v := hBv
  have hBpow : ∀ r : ℕ, (B ^ r).mulVec v = (c ^ r) • v := fun r => by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hBmul, smul_smul, pow_succ]
  let S₂ : Finset (AlgebraicClosure ℚ) := Finset.univ.image fun j : Fin (m + 1) => v j
  obtain ⟨r, hr, hfix₂⟩ := algClosure_rat_exists_pow_fix (σ ^ N) S₂
  have hfixv : (fun j => (σ ^ (N * r)) (v j)) = v := by
    ext j
    rw [pow_mul]
    exact hfix₂ (v j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have hfv : (f : _ → _)^[N * r] v = (c ^ r) • v := by
    rw [hiter r v, hfixv, hBpow r]
  have hcr0 : c ^ r ≠ 0 := fun h0 => hf_ne (N * r) v hv (by rw [hfv, h0, zero_smul])
  have hfix_pt : (g ^ (N * r)) • Projectivization.mk (AlgebraicClosure ℚ) v hv =
      Projectivization.mk (AlgebraicClosure ℚ) v hv := by
    rw [hg_iter (N * r) v hv, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (c ^ r) hcr0, hfv.symm⟩
  have hpow1 : g ^ (N * r) = 1 := Classical.not_not.mp fun hne =>
    hfree (g ^ (N * r)) hne _ hfix_pt
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨N * r, Nat.mul_pos hN hr, hpow1⟩

theorem freeSubgroupsBoundedBy_algClosure_rat {m : ℕ} (hm : 0 < m) :
    FreeSubgroupsBoundedBy m 3 (AlgebraicClosure ℚ) := by
  intro G hfree
  let φ : G →* (AlgebraicClosure ℚ ≃+* AlgebraicClosure ℚ) := (autProj hm _).comp G.subtype
  have hinj : Function.Injective φ := autProj_injective_of_actsFreely hm hfree
  have hper : ∀ τ ∈ φ.range, IsOfFinOrder τ := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨n, hn, hgn⟩ :=
      isOfFinOrder_iff_pow_eq_one.mp (algClosure_rat_free_isOfFinOrder hfree g)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, hgn, map_one]⟩
  have huniq := subsingleton_or_card_le_two_of_periodic φ.range hper
  have hg_uniq : ∀ g₁ g₂ : G, g₁ ≠ 1 → g₂ ≠ 1 → g₁ = g₂ := fun g₁ g₂ h₁ h₂ =>
    hinj (huniq (φ g₁) ⟨g₁, rfl⟩ (φ g₂) ⟨g₂, rfl⟩
      (fun h => h₁ (hinj (h.trans φ.map_one.symm)))
      (fun h => h₂ (hinj (h.trans φ.map_one.symm))))
  by_cases hex : ∃ g : G, g ≠ 1
  · obtain ⟨g₀, hg₀⟩ := hex
    have hsurj : Function.Surjective (fun b : Bool => if b then g₀ else (1 : G)) := fun g => by
      by_cases hg1 : g = 1
      · exact ⟨false, hg1.symm⟩
      · exact ⟨true, hg_uniq g₀ g hg₀ hg1⟩
    have hle : Cardinal.mk G ≤ 2 := by simpa using Cardinal.mk_le_of_surjective hsurj
    exact lt_of_le_of_lt hle (by exact_mod_cast (show 2 < 3 by omega))
  · have hsurj : Function.Surjective (fun _ : Unit => (1 : G)) := fun g =>
      ⟨(), (Classical.not_not.mp fun h => hex ⟨g, h⟩).symm⟩
    have hle : Cardinal.mk G ≤ 1 := by simpa using Cardinal.mk_le_of_surjective hsurj
    exact lt_of_le_of_lt hle (by exact_mod_cast (show 1 < 3 by omega))

lemma pg_infinite {m : ℕ} (hm : 0 < m) (K : Type*) [Field K] [Infinite K] :
    Infinite (PG m K) := by
  let i0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
  let i1 : Fin (m + 1) := ⟨1, Nat.succ_lt_succ hm⟩
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
  let emb : K → PG m K := fun c =>
    Projectivization.mk K (Pi.single i0 (1 : K) + c • Pi.single i1 (1 : K)) (fun h =>
      one_ne_zero (by
        have := congrFun h i0
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne h01, smul_zero, add_zero, Pi.zero_apply] at this
        exact this))
  refine Infinite.of_injective emb fun c₁ c₂ h => ?_
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
  have hu1 : (u : K) = 1 := by
    have := congrFun hu i0
    simp only [Pi.smul_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01,
      Units.smul_def, smul_eq_mul, mul_zero, add_zero, mul_one] at this
    exact this
  have hc : (u : K) * c₂ = c₁ := by
    have := congrFun hu i1
    simp only [Pi.smul_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01.symm,
      Units.smul_def, smul_eq_mul, mul_one, zero_add] at this
    exact this
  rw [hu1, one_mul] at hc
  exact hc.symm

lemma actsFreely_of_actsSharplyTransitively {m : ℕ} {K : Type*} [Field K]
    {G : Subgroup (PGammaL m K)} (hsharp : ActsSharplyTransitively G) :
    ActsFreely G := by
  intro g hg p hfix
  obtain ⟨_, _, huniq⟩ := hsharp p p
  exact hg ((huniq g hfix).trans (huniq 1 (one_smul G p)).symm)

lemma cardinal_eq_of_actsSharplyTransitively {m : ℕ} {K : Type*} [Field K]
    {G : Subgroup (PGammaL m K)} (hsharp : ActsSharplyTransitively G) (p₀ : PG m K) :
    Cardinal.mk G = Cardinal.mk (PG m K) := by
  refine Cardinal.mk_congr (Equiv.ofBijective (fun g : G => g • p₀) ⟨?_, ?_⟩)
  · intro g₁ g₂ heq
    obtain ⟨_, _, huniq⟩ := hsharp p₀ (g₂ • p₀)
    exact (huniq g₁ heq).trans (huniq g₂ rfl).symm
  · intro q
    obtain ⟨g, hg, _⟩ := hsharp p₀ q
    exact ⟨g, hg⟩

theorem noSharplyTransitive_algClosure_rat {m : ℕ} (hm : 0 < m) :
    NoSharplyTransitive m (AlgebraicClosure ℚ) := by
  intro G hsharp
  have hlt : Cardinal.mk G < 3 :=
    freeSubgroupsBoundedBy_algClosure_rat hm G (actsFreely_of_actsSharplyTransitively hsharp)
  have : Infinite (PG m (AlgebraicClosure ℚ)) := pg_infinite hm (AlgebraicClosure ℚ)
  let i0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
  let p₀ : PG m (AlgebraicClosure ℚ) :=
    Projectivization.mk _ (Pi.single i0 (1 : AlgebraicClosure ℚ)) (fun h =>
      one_ne_zero (by have := congrFun h i0; rwa [Pi.single_eq_same] at this))
  have hinf : Cardinal.aleph0 ≤ Cardinal.mk G := by
    rw [cardinal_eq_of_actsSharplyTransitively hsharp p₀]
    exact Cardinal.aleph0_le_mk _
  exact not_lt_of_ge (le_trans (Cardinal.natCast_lt_aleph0 (n := 3)).le hinf) hlt

end Mo509040PartA

namespace Mo509040Field

open Polynomial

abbrev k0 : Type := AlgebraicClosure ℚ
abbrev Var : Type := ℕ × ℕ
abbrev Poly : Type := MvPolynomial Var k0
abbrev RatFn : Type := FractionRing Poly
abbrev Kamb : Type := AlgebraicClosure RatFn

noncomputable def polyToK : Poly →+* Kamb :=
  (algebraMap RatFn Kamb).comp (algebraMap Poly RatFn)

lemma polyToK_injective : Function.Injective polyToK :=
  (RingHom.injective (algebraMap RatFn Kamb)).comp (IsFractionRing.injective Poly RatFn)

@[simp] lemma polyToK_eq_zero {p : Poly} : polyToK p = 0 ↔ p = 0 :=
  map_eq_zero_iff polyToK polyToK_injective

noncomputable def k0ToK : k0 →+* Kamb :=
  polyToK.comp MvPolynomial.C

noncomputable def xK (v : Var) : Kamb :=
  polyToK (MvPolynomial.X v)

noncomputable def SubPoly (S : Set Var) : Subalgebra k0 Poly :=
  Algebra.adjoin k0 (MvPolynomial.X '' S)

lemma mem_subPoly_iff {S : Set Var} {p : Poly} :
    p ∈ SubPoly S ↔ (p.vars : Set Var) ⊆ S := by
  constructor
  · intro hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨v, hv, rfl⟩
      simpa [MvPolynomial.vars_X] using hv
    | algebraMap r =>
      simp [MvPolynomial.algebraMap_eq, MvPolynomial.vars_C]
    | add x y _ _ ihx ihy =>
      refine Set.Subset.trans (MvPolynomial.vars_add_subset x y) ?_
      rw [Finset.coe_union]; exact Set.union_subset ihx ihy
    | mul x y _ _ ihx ihy =>
      refine Set.Subset.trans (MvPolynomial.vars_mul x y) ?_
      rw [Finset.coe_union]; exact Set.union_subset ihx ihy
  · intro hp
    rw [p.as_sum]
    refine Subalgebra.sum_mem _ fun d hd => ?_
    rw [MvPolynomial.monomial_eq]
    refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
    refine Subalgebra.prod_mem _ fun v hv => Subalgebra.pow_mem _ ?_ _
    exact Algebra.subset_adjoin
      ⟨v, hp ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨d, hd, hv⟩), rfl⟩

noncomputable def subPolyToK (S : Set Var) : SubPoly S →+* Kamb :=
  polyToK.comp (SubPoly S).val.toRingHom

lemma subPolyToK_injective (S : Set Var) : Function.Injective (subPolyToK S) :=
  polyToK_injective.comp Subtype.val_injective

noncomputable def ESub (S : Set Var) : Subfield Kamb :=
  Subfield.closure (Set.range (subPolyToK S))

lemma polyToK_mem_ESub {S : Set Var} {p : Poly} (hp : (p.vars : Set Var) ⊆ S) :
    polyToK p ∈ ESub S :=
  Subfield.subset_closure ⟨⟨p, mem_subPoly_iff.mpr hp⟩, rfl⟩

lemma k0ToK_mem_ESub (S : Set Var) (c : k0) : k0ToK c ∈ ESub S :=
  polyToK_mem_ESub (by simp [MvPolynomial.vars_C])

lemma xK_mem_ESub {S : Set Var} {v : Var} (hv : v ∈ S) : xK v ∈ ESub S :=
  polyToK_mem_ESub (by simpa [MvPolynomial.vars_X] using hv)

lemma mem_ESub_iff (S : Set Var) (x : Kamb) :
    x ∈ ESub S ↔ ∃ a b : SubPoly S, b ≠ 0 ∧ x * subPolyToK S b = subPolyToK S a := by
  let K' : Subfield Kamb :=
    { carrier := {x | ∃ a b : SubPoly S, b ≠ 0 ∧ x * subPolyToK S b = subPolyToK S a}
      mul_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        rw [map_mul, map_mul]
        linear_combination (y * subPolyToK S b₂) * h₁ + (subPolyToK S a₁) * h₂
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        rw [map_mul, map_add, map_mul, map_mul]
        linear_combination subPolyToK S b₂ * h₁ + subPolyToK S b₁ * h₂
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro x ⟨a, b, hb, h⟩; exact ⟨-a, b, hb, by rw [map_neg, neg_mul, h]⟩
      inv_mem' := by
        rintro x ⟨a, b, hb, h⟩
        by_cases hx : x = 0
        · exact ⟨0, 1, one_ne_zero, by simp [hx]⟩
        · have ha : a ≠ 0 := by
            rintro rfl; rw [map_zero] at h
            exact (mul_eq_zero.mp h).elim hx fun hb0 =>
              hb (subPolyToK_injective S (hb0.trans (map_zero _).symm))
          exact ⟨b, a, ha, by rw [← h, inv_mul_cancel_left₀ hx]⟩ }
  have heq : ESub S = K' := le_antisymm
    (Subfield.closure_le.mpr (by rintro _ ⟨a, rfl⟩; exact ⟨a, 1, one_ne_zero, by simp⟩))
    (by
      rintro x ⟨a, b, hb, h⟩
      have hb0 : subPolyToK S b ≠ 0 := fun hb0 =>
        hb (subPolyToK_injective S (hb0.trans (map_zero _).symm))
      rw [(eq_div_iff hb0).mpr h, div_eq_mul_inv]
      exact (ESub S).mul_mem (Subfield.subset_closure ⟨a, rfl⟩)
        ((ESub S).inv_mem (Subfield.subset_closure ⟨b, rfl⟩)))
  exact SetLike.ext_iff.mp heq x

/-- Relative algebraic closure of `F : Subfield Kamb` inside `Kamb`. -/
noncomputable def relAlgClosure (F : Subfield Kamb) : Subfield Kamb where
  carrier := {x : Kamb | IsIntegral F x}
  mul_mem' ha hb := ha.mul hb
  one_mem' := isIntegral_one
  add_mem' ha hb := ha.add hb
  zero_mem' := isIntegral_zero
  neg_mem' ha := ha.neg
  inv_mem' := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]; exact isIntegral_zero
    · exact ((isAlgebraic_iff_isIntegral.mpr hx).inv).isIntegral

/-- Relative algebraic closure of `k0(S)` inside `Kamb`. -/
noncomputable def LSub (S : Set Var) : Subfield Kamb :=
  relAlgClosure (ESub S)

lemma ESub_le_LSub (S : Set Var) : ESub S ≤ LSub S :=
  fun x hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : ESub S))

lemma mem_LSub_of_poly_eval {S : Set Var} {x : Kamb} (P : Poly[X]) (hP : P ≠ 0)
    (hvars : ∀ n, ((P.coeff n).vars : Set Var) ⊆ S)
    (heval : Polynomial.eval₂ polyToK x P = 0) : x ∈ LSub S := by
  let Q : (ESub S)[X] := ∑ n ∈ P.support,
    Polynomial.monomial n ⟨polyToK (P.coeff n), polyToK_mem_ESub (hvars n)⟩
  have hQ_coeff : ∀ n, (Q.coeff n : Kamb) = polyToK (P.coeff n) := fun n => by
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hn : n ∈ P.support
    · rw [Finset.sum_eq_single n (fun m _ hm => if_neg hm) (fun h => absurd hn h), if_pos rfl]
    · rw [Finset.sum_eq_zero fun m hm => if_neg (fun h : m = n => hn (h ▸ hm))]
      rw [Polynomial.mem_support_iff, not_not] at hn
      simp [hn]
  have hQ0 : Q ≠ 0 := by
    obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.mpr
      (fun h => hP (Polynomial.support_eq_empty.mp h))
    intro h0
    have : (Q.coeff n : Kamb) = 0 := by simp [h0]
    rw [hQ_coeff, polyToK_eq_zero] at this
    exact Polynomial.mem_support_iff.mp hn this
  have hQeval : Polynomial.aeval x Q = 0 := by
    have hdeg : Q.natDegree ≤ P.natDegree := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      fun n hn => Subtype.ext (by
        rw [hQ_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hn, map_zero]; rfl)
    rw [Polynomial.aeval_def,
      Polynomial.eval₂_eq_sum_range' (algebraMap (ESub S) Kamb) (Nat.lt_succ_of_le hdeg)]
    rw [Polynomial.eval₂_eq_sum_range] at heval
    rw [← heval]
    exact Finset.sum_congr rfl fun n _ => by
      change (Q.coeff n : Kamb) * x ^ n = polyToK (P.coeff n) * x ^ n
      rw [hQ_coeff]
  exact (show IsAlgebraic (ESub S) x from ⟨Q, hQ0, hQeval⟩).isIntegral

lemma exists_poly_eval_of_mem_LSub {S : Set Var} {x : Kamb} (hx : x ∈ LSub S) :
    ∃ P : Poly[X], P ≠ 0 ∧ (∀ n, ((P.coeff n).vars : Set Var) ⊆ S) ∧
      Polynomial.eval₂ polyToK x P = 0 := by
  obtain ⟨Q, hQ_monic, hQ_eval⟩ := hx
  have hden : ∀ n, ∃ a b : SubPoly S, b ≠ 0 ∧
      (Q.coeff n : Kamb) * subPolyToK S b = subPolyToK S a :=
    fun n => (mem_ESub_iff S _).mp (Q.coeff n).2
  choose a b hb hab using hden
  let D : SubPoly S := ∏ n ∈ Q.support, b n
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ => hb n
  let c : ℕ → SubPoly S := fun n =>
    if n ∈ Q.support then a n * ∏ m ∈ Q.support.erase n, b m else 0
  have hc_eq : ∀ n ∈ Q.support, subPolyToK S (c n) = (Q.coeff n : Kamb) * subPolyToK S D := by
    intro n hn
    have hsplit : D = b n * ∏ m ∈ Q.support.erase n, b m :=
      (Finset.mul_prod_erase Q.support b hn).symm
    simp only [c, if_pos hn, hsplit, map_mul, ← mul_assoc, hab n]
  let P : Poly[X] := ∑ n ∈ Q.support, Polynomial.monomial n (c n : Poly)
  have hP_coeff : ∀ n, P.coeff n = (c n : Poly) := fun n => by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hn : n ∈ Q.support
    · rw [Finset.sum_eq_single n (fun m _ hm => if_neg hm) (fun h => absurd hn h), if_pos rfl]
    · rw [Finset.sum_eq_zero fun m hm => if_neg (fun h : m = n => hn (h ▸ hm))]
      simp [c, if_neg hn]
  refine ⟨P, ?_, ?_, ?_⟩
  · have hmem : Q.natDegree ∈ Q.support := Polynomial.mem_support_iff.mpr (by
      change Q.leadingCoeff ≠ 0; rw [hQ_monic.leadingCoeff]; exact one_ne_zero)
    intro hP0
    have h0 : subPolyToK S (c Q.natDegree) = 0 := by
      change polyToK (c Q.natDegree : Poly) = 0
      rw [← hP_coeff, hP0, Polynomial.coeff_zero, map_zero]
    have hlc : (Q.coeff Q.natDegree : Kamb) = 1 := by
      change (Q.leadingCoeff : Kamb) = 1; rw [hQ_monic.leadingCoeff]; rfl
    rw [hc_eq _ hmem, hlc, one_mul] at h0
    exact hD0 (subPolyToK_injective S (h0.trans (map_zero _).symm))
  · intro n; rw [hP_coeff]; exact mem_subPoly_iff.mp (c n).2
  · have hsup : P.support ⊆ Q.support := fun n hn => by
      rw [Polynomial.mem_support_iff, hP_coeff] at hn
      by_contra hnot
      exact hn (by simp [c, if_neg hnot])
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      Finset.sum_subset hsup (fun n _ hn => by
        rw [Polynomial.mem_support_iff, not_not] at hn; simp [hn])]
    have hmul : ∑ n ∈ Q.support, polyToK (P.coeff n) * x ^ n =
        (∑ n ∈ Q.support, (Q.coeff n : Kamb) * x ^ n) * subPolyToK S D := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hP_coeff]
      change subPolyToK S (c n) * x ^ n = _
      rw [hc_eq n hn]; ring
    rw [hmul]
    have hQe : ∑ n ∈ Q.support, (Q.coeff n : Kamb) * x ^ n = 0 := by
      rwa [Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hQ_eval
    rw [hQe, zero_mul]

lemma ESub_mono {S T : Set Var} (h : S ⊆ T) : ESub S ≤ ESub T := by
  rw [ESub, Subfield.closure_le]
  rintro _ ⟨a, rfl⟩
  exact polyToK_mem_ESub (Set.Subset.trans (mem_subPoly_iff.mp a.2) h)

lemma LSub_mono {S T : Set Var} (h : S ⊆ T) : LSub S ≤ LSub T := by
  intro x hx
  obtain ⟨P, hP0, hvars, heval⟩ := exists_poly_eval_of_mem_LSub hx
  exact mem_LSub_of_poly_eval P hP0 (fun n => Set.Subset.trans (hvars n) h) heval

lemma LSub_exists_finset {S : Set Var} {x : Kamb} (hx : x ∈ LSub S) :
    ∃ F : Finset Var, (F : Set Var) ⊆ S ∧ x ∈ LSub (F : Set Var) := by
  obtain ⟨P, hP0, hvars, heval⟩ := exists_poly_eval_of_mem_LSub hx
  let F : Finset Var := P.support.biUnion fun n => (P.coeff n).vars
  refine ⟨F, ?_, mem_LSub_of_poly_eval P hP0 ?_ heval⟩
  · intro v hv
    rw [Finset.mem_coe, Finset.mem_biUnion] at hv
    rcases hv with ⟨n, _, hn⟩
    exact hvars n hn
  · intro n v hv
    by_cases hn : n ∈ P.support
    · exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨n, hn, hv⟩)
    · rw [Polynomial.mem_support_iff, not_not] at hn
      rw [hn] at hv; simp at hv

lemma LSub_iUnion (S : ℕ → Set Var) (hmono : Monotone S) :
    LSub (⋃ n, S n) = ⨆ n, LSub (S n) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨F, hFS, hxF⟩ := LSub_exists_finset hx
    have hex : ∀ G : Finset Var, (G : Set Var) ⊆ ⋃ n, S n → ∃ N, (G : Set Var) ⊆ S N := by
      intro G
      induction G using Finset.cons_induction with
      | empty => intro _; exact ⟨0, by simp⟩
      | cons v s hvs ih =>
        intro hGS
        obtain ⟨N₁, hN₁⟩ := ih (fun u hu => hGS (Finset.mem_coe.mpr (Finset.mem_cons_of_mem hu)))
        obtain ⟨N₂, hN₂⟩ := Set.mem_iUnion.mp
          (hGS (Finset.mem_coe.mpr (Finset.mem_cons_self v s)))
        refine ⟨max N₁ N₂, ?_⟩
        rw [Finset.coe_cons, Set.insert_subset_iff]
        exact ⟨hmono (le_max_right _ _) hN₂,
          Set.Subset.trans hN₁ (hmono (le_max_left _ _))⟩
    obtain ⟨N, hN⟩ := hex F hFS
    exact (le_iSup (fun n => LSub (S n)) N) (LSub_mono hN hxF)
  · exact iSup_le fun n => LSub_mono (Set.subset_iUnion S n)

lemma isIntegral_subfield_of_le {F E : Subfield Kamb} (hle : F ≤ E) {y : E}
    (hy : IsIntegral F (y : Kamb)) :
    @IsIntegral F E _ _ (Subfield.inclusion hle).toAlgebra y := by
  let _ : Algebra F E := (Subfield.inclusion hle).toAlgebra
  obtain ⟨Q, hQm, hQe⟩ := hy
  refine ⟨Q, hQm, Subtype.ext ?_⟩
  rw [Polynomial.eval₂_eq_sum_range, AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
  rw [Polynomial.eval₂_eq_sum_range] at hQe
  rw [← hQe]
  exact Finset.sum_congr rfl fun _ _ => rfl

lemma relAlgClosure_le_self (F : Subfield Kamb) : F ≤ relAlgClosure F :=
  fun x hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : F))

lemma relAlgClosure_idem (F : Subfield Kamb) :
    relAlgClosure (relAlgClosure F) = relAlgClosure F := by
  apply le_antisymm _ (relAlgClosure_le_self _)
  intro r hr
  let _ : Algebra F (relAlgClosure F) := (Subfield.inclusion (relAlgClosure_le_self F)).toAlgebra
  have : IsScalarTower F (relAlgClosure F) Kamb := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral F (relAlgClosure F) :=
    ⟨fun y => isIntegral_subfield_of_le (relAlgClosure_le_self F) y.2⟩
  exact isIntegral_trans (R := F) r hr

lemma relAlgClosure_mono {F E : Subfield Kamb} (h : F ≤ E) :
    relAlgClosure F ≤ relAlgClosure E := by
  intro x ⟨Q, hQm, hQe⟩
  refine ⟨Q.map (Subfield.inclusion h), hQm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hQe

lemma relAlgClosure_isAlgClosed (F : Subfield Kamb) : IsAlgClosed (relAlgClosure F) := by
  refine IsAlgClosed.of_exists_root _ fun P hPmonic hPirr => ?_
  have hdeg : (P.map (relAlgClosure F).subtype).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (relAlgClosure F).subtype_injective]
    exact hPirr.degree_pos.ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (P.map (relAlgClosure F).subtype) hdeg
  have halg_over : r ∈ relAlgClosure (relAlgClosure F) :=
    ⟨P, hPmonic, by rwa [Polynomial.eval₂_eq_eval_map]⟩
  have hr_mem : r ∈ relAlgClosure F := (relAlgClosure_idem F) ▸ halg_over
  refine ⟨⟨r, hr_mem⟩, Subtype.ext ?_⟩
  rw [Polynomial.IsRoot, Polynomial.eval_map] at hr
  simpa [Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range] using hr

instance instIsAlgClosedLSub (S : Set Var) : IsAlgClosed (LSub S) :=
  relAlgClosure_isAlgClosed (ESub S)

lemma LSub_univ : LSub Set.univ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hR : Set.range (algebraMap RatFn Kamb) ≤ ESub Set.univ := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Poly) q
    simp only [map_div₀]
    exact (ESub Set.univ).div_mem (polyToK_mem_ESub (Set.subset_univ _))
      (polyToK_mem_ESub (Set.subset_univ _))
  obtain ⟨Q, hQm, hQe⟩ := Algebra.IsIntegral.isIntegral (R := RatFn) x
  let Q' : (ESub Set.univ)[X] :=
    Q.map (RingHom.codRestrict (algebraMap RatFn Kamb) (ESub Set.univ) (fun r => hR ⟨r, rfl⟩))
  refine ⟨Q', hQm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hQe

/-! ### Algebraic independence of disjoint variables over `LSub S` -/

lemma algIndep_ESub_of_disjoint {S Z : Set Var} (hdisj : Disjoint S Z) :
    AlgebraicIndependent (ESub S) (fun z : Z => xK z.1) := by
  rw [algebraicIndependent_iff]
  intro Q hQeval
  by_contra hQ0
  have hden : ∀ d : Z →₀ ℕ, ∃ a b : SubPoly S, b ≠ 0 ∧
      ((MvPolynomial.coeff d Q : ESub S) : Kamb) * subPolyToK S b = subPolyToK S a :=
    fun d => (mem_ESub_iff S _).mp (MvPolynomial.coeff d Q).2
  choose a b hb hab using hden
  let D : SubPoly S := ∏ d ∈ Q.support, b d
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun d _ => hb d
  let c : (Z →₀ ℕ) → SubPoly S := fun d =>
    if d ∈ Q.support then a d * ∏ e ∈ Q.support.erase d, b e else 0
  have hc : ∀ d ∈ Q.support,
      subPolyToK S (c d) = ((MvPolynomial.coeff d Q : ESub S) : Kamb) * subPolyToK S D := by
    intro d hd
    have hsplit : D = b d * ∏ e ∈ Q.support.erase d, b e :=
      (Finset.mul_prod_erase Q.support b hd).symm
    simp only [c, if_pos hd, hsplit, map_mul, ← mul_assoc, hab d]
  have hpoly : ∑ d ∈ Q.support, (c d : Poly) *
      MvPolynomial.monomial (d.mapDomain Subtype.val) (1 : k0) = 0 := by
    apply polyToK_injective
    rw [map_zero, map_sum]
    have hmon : ∀ d : Z →₀ ℕ,
        polyToK (MvPolynomial.monomial (d.mapDomain Subtype.val) (1 : k0)) =
          d.prod (fun z e => xK z.1 ^ e) := by
      intro d
      rw [MvPolynomial.monomial_eq, map_mul, show polyToK (MvPolynomial.C 1) = 1 from map_one _,
        one_mul, Finsupp.prod_mapDomain_index_inj Subtype.val_injective, Finsupp.prod,
        Finsupp.prod, map_prod]
      exact Finset.prod_congr rfl fun z _ => by rw [map_pow]; rfl
    have heq : ∑ d ∈ Q.support, polyToK ((c d : Poly) *
          MvPolynomial.monomial (d.mapDomain Subtype.val) 1) =
        MvPolynomial.aeval (fun z : Z => xK z.1) Q * subPolyToK S D := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [map_mul, hmon d, Finsupp.prod]
      change subPolyToK S (c d) * _ = ((MvPolynomial.coeff d Q : ESub S) : Kamb) * _ * _
      rw [hc d hd]; ring
    rw [heq, hQeval, zero_mul]
  obtain ⟨d₀, hd₀⟩ := Finset.nonempty_iff_ne_empty.mpr
    (fun h => hQ0 (MvPolynomial.support_eq_empty.mp h))
  have hcd₀ : (c d₀ : Poly) ≠ 0 := by
    intro h0
    have h1 : subPolyToK S (c d₀) = 0 := by change polyToK (c d₀ : Poly) = 0; simp [h0]
    rw [hc d₀ hd₀] at h1
    have hq0 : ((MvPolynomial.coeff d₀ Q : ESub S) : Kamb) ≠ 0 :=
      fun h => MvPolynomial.mem_support_iff.mp hd₀ (Subtype.ext h)
    have hD0' : subPolyToK S D = 0 := (mul_eq_zero.mp h1).resolve_left hq0
    exact hD0 (subPolyToK_injective S (hD0'.trans (map_zero _).symm))
  obtain ⟨m₀, hm₀⟩ := Finset.nonempty_iff_ne_empty.mpr
    (fun h => hcd₀ (MvPolynomial.support_eq_empty.mp h))
  have hm₀_sub : ∀ v ∈ m₀.support, v ∈ S := fun v hv =>
    (mem_subPoly_iff.mp (c d₀).2) ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨m₀, hm₀, hv⟩)
  have hcoeff := congrArg (MvPolynomial.coeff (m₀ + d₀.mapDomain Subtype.val)) hpoly
  simp only [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, MvPolynomial.coeff_mul_monomial']
    at hcoeff
  have hsingle : ∀ d ∈ Q.support,
      (if d.mapDomain Subtype.val ≤ m₀ + d₀.mapDomain Subtype.val then
        (c d : Poly).coeff (m₀ + d₀.mapDomain Subtype.val - d.mapDomain Subtype.val) else 0) =
      if d = d₀ then (c d₀ : Poly).coeff m₀ else 0 := by
    intro d _
    by_cases heq : d = d₀
    · subst heq; simp
    · rw [if_neg heq]
      split_ifs with hle
      · by_contra hne
        have hmem_s :
            m₀ + d₀.mapDomain Subtype.val - d.mapDomain Subtype.val ∈ (c d : Poly).support :=
          MvPolynomial.mem_support_iff.mpr hne
        have hsub_d : ∀ v ∈ (m₀ + d₀.mapDomain Subtype.val - d.mapDomain Subtype.val).support,
            v ∈ S := fun v hv =>
          (mem_subPoly_iff.mp (c d).2)
            ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨_, hmem_s, hv⟩)
        apply heq
        ext ⟨v, hvZ⟩
        have hvnotS : v ∉ S := Set.disjoint_right.mp hdisj hvZ
        have hm₀v : m₀ v = 0 := Classical.not_not.mp fun h0 =>
          hvnotS (hm₀_sub v (Finsupp.mem_support_iff.mpr h0))
        have hmap_eq : ∀ f : Z →₀ ℕ,
            Finsupp.mapDomain Subtype.val f v = f ⟨v, hvZ⟩ := fun f =>
          Finsupp.mapDomain_apply Subtype.val_injective f ⟨v, hvZ⟩
        have hle_v : d ⟨v, hvZ⟩ ≤ d₀ ⟨v, hvZ⟩ := by
          have := hle v
          rw [Finsupp.add_apply, hm₀v, zero_add, hmap_eq, hmap_eq] at this
          exact this
        have hdiff_v : d₀ ⟨v, hvZ⟩ - d ⟨v, hvZ⟩ = 0 := Classical.not_not.mp fun h0 =>
          hvnotS (hsub_d v (Finsupp.mem_support_iff.mpr (by
            rwa [Finsupp.tsub_apply, Finsupp.add_apply, hm₀v, zero_add, hmap_eq, hmap_eq])))
        omega
      · rfl
  simp only [mul_one] at hcoeff
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' Q.support d₀, if_pos hd₀] at hcoeff
  exact MvPolynomial.mem_support_iff.mp hm₀ hcoeff

lemma algIndep_of_algExtension {F E : Subfield Kamb} (hle : F ≤ E)
    (halg : ∀ x ∈ E, IsIntegral F x) {ι : Type*} {y : ι → Kamb}
    (hind : AlgebraicIndependent F y) : AlgebraicIndependent E y := by
  let _ : Algebra F E := (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower F E Kamb := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsAlgebraic F E :=
    ⟨fun x => (isIntegral_subfield_of_le hle (halg x.1 x.2)).isAlgebraic⟩
  exact (Algebra.IsAlgebraic.algebraicIndependent_iff F E).mp hind

lemma algIndep_LSub_of_disjoint {S Z : Set Var} (hdisj : Disjoint S Z) :
    AlgebraicIndependent (LSub S) (fun z : Z => xK z.1) :=
  algIndep_of_algExtension (ESub_le_LSub S) (fun _ hx => hx) (algIndep_ESub_of_disjoint hdisj)

/-! ### Exact intersection formula `LSub (S ∩ T) = LSub S ⊓ LSub T` -/

noncomputable def splitPolyOutside (T : Set Var) [DecidablePred (· ∈ T)] :
    Poly →+* MvPolynomial (↥(Tᶜ : Set Var)) Poly :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) (fun v : Var =>
    if hv : v ∈ T then MvPolynomial.C (MvPolynomial.X v)
    else MvPolynomial.X ⟨v, hv⟩)

lemma splitPolyOutside_eval (T : Set Var) [DecidablePred (· ∈ T)] (p : Poly) :
    MvPolynomial.eval₂ polyToK (fun z : (Tᶜ : Set Var) => xK z.1)
      (splitPolyOutside T p) = polyToK p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [splitPolyOutside, MvPolynomial.eval₂Hom_C, RingHom.coe_comp, Function.comp_apply,
      MvPolynomial.eval₂_C]
  | add p q ihp ihq => rw [map_add, MvPolynomial.eval₂_add, ihp, ihq, map_add]
  | mul_X p v ih =>
    rw [map_mul, MvPolynomial.eval₂_mul, ih, map_mul]
    refine congrArg (polyToK p * ·) ?_
    rw [splitPolyOutside, MvPolynomial.eval₂Hom_X']
    split_ifs with hv
    · exact MvPolynomial.eval₂_C polyToK (fun z : (Tᶜ : Set Var) => xK z.1) (MvPolynomial.X v)
    · exact MvPolynomial.eval₂_X polyToK (fun z : (Tᶜ : Set Var) => xK z.1) ⟨v, hv⟩

lemma splitPolyOutside_vars {S T : Set Var} [DecidablePred (· ∈ T)] {p : Poly}
    (hp : (p.vars : Set Var) ⊆ S) (α : (Tᶜ : Set Var) →₀ ℕ) :
    (((splitPolyOutside T p).coeff α).vars : Set Var) ⊆ S ∩ T := by
  have hmem := mem_subPoly_iff.mpr hp
  clear hp
  induction hmem using Algebra.adjoin_induction generalizing α with
  | mem u hu =>
    rcases hu with ⟨v, hvS, rfl⟩
    rw [splitPolyOutside, MvPolynomial.eval₂Hom_X']
    split_ifs with hvT
    · rw [MvPolynomial.coeff_C]
      split_ifs
      · simpa [MvPolynomial.vars_X] using ⟨hvS, hvT⟩
      · simp
    · rw [MvPolynomial.coeff_X]
      split_ifs <;> simp
  | algebraMap c =>
    rw [MvPolynomial.algebraMap_eq, splitPolyOutside, MvPolynomial.eval₂Hom_C,
      RingHom.coe_comp, Function.comp_apply, MvPolynomial.coeff_C]
    split_ifs <;> simp [MvPolynomial.vars_C]
  | add q₁ q₂ _ _ ih₁ ih₂ =>
    rw [map_add, MvPolynomial.coeff_add]
    refine Set.Subset.trans (MvPolynomial.vars_add_subset _ _) ?_
    rw [Finset.coe_union]; exact Set.union_subset (ih₁ α) (ih₂ α)
  | mul q₁ q₂ _ _ ih₁ ih₂ =>
    rw [map_mul, MvPolynomial.coeff_mul]
    refine Set.Subset.trans (MvPolynomial.vars_sum_subset _ _) ?_
    intro w hw
    rw [Finset.mem_coe, Finset.mem_biUnion] at hw
    rcases hw with ⟨⟨α₁, α₂⟩, _, hw'⟩
    have hw'' := MvPolynomial.vars_mul _ _ hw'
    rw [Finset.mem_union] at hw''
    exact hw''.elim (fun h => ih₁ α₁ h) (fun h => ih₂ α₂ h)

lemma LSub_inter (S T : Set Var) : LSub (S ∩ T) = LSub S ⊓ LSub T := by
  apply le_antisymm
  · exact le_inf (LSub_mono Set.inter_subset_left) (LSub_mono Set.inter_subset_right)
  · rintro x ⟨hxS, hxT⟩
    obtain ⟨P, hP0, hPvars, hPeval⟩ := exists_poly_eval_of_mem_LSub hxS
    classical
    let Z : Set Var := Tᶜ
    have hind := algIndep_LSub_of_disjoint (disjoint_compl_right : Disjoint T Z)
    have hsplit_inj : ∀ p : Poly, splitPolyOutside T p = 0 → p = 0 := fun p hp =>
      polyToK_injective (by rw [← splitPolyOutside_eval T p, hp, MvPolynomial.eval₂_zero,
        map_zero])
    let liftCoeff (n : ℕ) : MvPolynomial Z (LSub T) :=
      ∑ α ∈ (splitPolyOutside T (P.coeff n)).support,
        MvPolynomial.monomial α
          ⟨polyToK ((splitPolyOutside T (P.coeff n)).coeff α),
            ESub_le_LSub T (polyToK_mem_ESub
              (Set.Subset.trans (splitPolyOutside_vars (hPvars n) α) Set.inter_subset_right))⟩
    let R : MvPolynomial Z (LSub T) :=
      ∑ n ∈ P.support, liftCoeff n * MvPolynomial.C (⟨x, hxT⟩ ^ n)
    have hReval : MvPolynomial.aeval (fun z : Z => xK z.1) R = 0 := by
      simp only [R, map_sum, map_mul, MvPolynomial.aeval_C]
      have hterm : ∀ n ∈ P.support,
          MvPolynomial.aeval (fun z : Z => xK z.1) (liftCoeff n) = polyToK (P.coeff n) := by
        intro n _
        rw [← splitPolyOutside_eval T (P.coeff n), MvPolynomial.eval₂_eq]
        simp only [liftCoeff, map_sum, MvPolynomial.aeval_monomial, Finsupp.prod]
        exact Finset.sum_congr rfl fun α _ => rfl
      have hev : ∑ n ∈ P.support, MvPolynomial.aeval (fun z : Z => xK z.1) (liftCoeff n) *
          (algebraMap (LSub T) Kamb) (⟨x, hxT⟩ ^ n) = Polynomial.eval₂ polyToK x P := by
        rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
        exact Finset.sum_congr rfl fun n hn => by rw [hterm n hn]; rfl
      rw [hev, hPeval]
    have hR0 : R = 0 := algebraicIndependent_iff.mp hind R hReval
    obtain ⟨n₀, hn₀⟩ := Finset.nonempty_iff_ne_empty.mpr
      (fun h => hP0 (Polynomial.support_eq_empty.mp h))
    have hsp_ne : splitPolyOutside T (P.coeff n₀) ≠ 0 := fun h =>
      Polynomial.mem_support_iff.mp hn₀ (hsplit_inj _ h)
    obtain ⟨α₀, hα₀⟩ := Finset.nonempty_iff_ne_empty.mpr
      (fun h => hsp_ne (MvPolynomial.support_eq_empty.mp h))
    let P' : Poly[X] := ∑ n ∈ P.support,
      Polynomial.monomial n ((splitPolyOutside T (P.coeff n)).coeff α₀)
    have hP'_coeff : ∀ n, P'.coeff n = (splitPolyOutside T (P.coeff n)).coeff α₀ := fun n => by
      simp only [P', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hn : n ∈ P.support
      · rw [Finset.sum_eq_single n (fun m _ hm => if_neg hm) (fun h => absurd hn h), if_pos rfl]
      · rw [Finset.sum_eq_zero fun m hm => if_neg (fun h : m = n => hn (h ▸ hm))]
        rw [Polynomial.mem_support_iff, not_not] at hn; simp [hn]
    refine mem_LSub_of_poly_eval P' ?_ ?_ ?_
    · intro h0
      have := congrArg (fun q : Poly[X] => q.coeff n₀) h0
      rw [hP'_coeff, Polynomial.coeff_zero] at this
      exact MvPolynomial.mem_support_iff.mp hα₀ this
    · intro n; rw [hP'_coeff]; exact splitPolyOutside_vars (hPvars n) α₀
    · have hcoeff0 : ((MvPolynomial.coeff α₀ R : LSub T) : Kamb) = 0 := by
        rw [hR0, MvPolynomial.coeff_zero]; rfl
      have hlift_c : ∀ n, ((MvPolynomial.coeff α₀ (liftCoeff n) : LSub T) : Kamb) =
          polyToK ((splitPolyOutside T (P.coeff n)).coeff α₀) := fun n => by
        simp only [liftCoeff, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        by_cases hmem : α₀ ∈ (splitPolyOutside T (P.coeff n)).support
        · rw [Finset.sum_eq_single α₀ (fun β _ hβ => if_neg hβ) (fun h => absurd hmem h),
            if_pos rfl]
        · rw [Finset.sum_eq_zero fun β hβ => if_neg (fun h : β = α₀ => hmem (h ▸ hβ))]
          rw [MvPolynomial.mem_support_iff, not_not] at hmem; rw [hmem, map_zero]; rfl
      have hRc : ((MvPolynomial.coeff α₀ R : LSub T) : Kamb) =
          ∑ n ∈ P.support, polyToK ((splitPolyOutside T (P.coeff n)).coeff α₀) * x ^ n := by
        simp only [R, MvPolynomial.coeff_sum, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_comm, MvPolynomial.coeff_C_mul, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
          hlift_c, mul_comm]
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      have hsub : P'.support ⊆ P.support := fun n hn => by
        rw [Polynomial.mem_support_iff, hP'_coeff] at hn
        by_contra hnot
        rw [Polynomial.mem_support_iff, not_not] at hnot
        simp [hnot] at hn
      rw [Finset.sum_subset hsub (fun n _ hn => by
        rw [Polynomial.mem_support_iff, not_not] at hn; simp [hn])]
      simp_rw [hP'_coeff]
      rw [← hRc, hcoeff0]

/-! ### Automorphism extensions and generic matrix lemmas -/

/-- Extend a ring automorphism of an integral domain embedded in `Kamb` to the subfield it
generates. -/
lemma extend_aut_subfieldClosure {R : Type*} [CommRing R] [IsDomain R]
    (ι : R →+* Kamb) (hι : Function.Injective ι) (α : R ≃+* R) :
    ∃ β : Subfield.closure (Set.range ι) ≃+* Subfield.closure (Set.range ι),
      ∀ r : R, (β ⟨ι r, Subfield.subset_closure ⟨r, rfl⟩⟩ : Kamb) = ι (α r) := by
  let F : Subfield Kamb := Subfield.closure (Set.range ι)
  have hι0 : ∀ {b : R}, b ≠ 0 → ι b ≠ 0 := fun hb h => hb (hι (h.trans ι.map_zero.symm))
  have hfrac : ∀ w ∈ F, ∃ a b : R, b ≠ 0 ∧ w * ι b = ι a := by
    let K' : Subfield Kamb :=
      { carrier := {w | ∃ a b : R, b ≠ 0 ∧ w * ι b = ι a}
        mul_mem' := by
          rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
          refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          rw [map_mul, map_mul]; linear_combination (y * ι b₂) * h₁ + ι a₁ * h₂
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
          refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          rw [map_mul, map_add, map_mul, map_mul]; linear_combination ι b₂ * h₁ + ι b₁ * h₂
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        neg_mem' := by rintro x ⟨a, b, hb, h⟩; exact ⟨-a, b, hb, by rw [map_neg, neg_mul, h]⟩
        inv_mem' := by
          rintro x ⟨a, b, hb, h⟩
          by_cases hx : x = 0
          · exact ⟨0, 1, one_ne_zero, by simp [hx]⟩
          · have ha : a ≠ 0 := fun ha0 => by
              rw [ha0, map_zero] at h; exact (mul_eq_zero.mp h).elim hx (hι0 hb)
            exact ⟨b, a, ha, by rw [← h, inv_mul_cancel_left₀ hx]⟩ }
    have hle : F ≤ K' := Subfield.closure_le.mpr
      (by rintro _ ⟨a, rfl⟩; exact ⟨a, 1, one_ne_zero, by simp⟩)
    exact fun w hw => hle hw
  let mkMap (γ : R ≃+* R) (w : F) : F :=
    let a := (hfrac w.1 w.2).choose
    let b := (hfrac w.1 w.2).choose_spec.choose
    ⟨ι (γ a) * (ι (γ b))⁻¹,
      F.mul_mem (Subfield.subset_closure ⟨γ a, rfl⟩)
        (F.inv_mem (Subfield.subset_closure ⟨γ b, rfl⟩))⟩
  have hmk_spec : ∀ (γ : R ≃+* R) (w : F) (a b : R), b ≠ 0 → w.1 * ι b = ι a →
      (mkMap γ w : Kamb) * ι (γ b) = ι (γ a) := by
    intro γ w a b hb hab
    set a₀ := (hfrac w.1 w.2).choose
    set b₀ := (hfrac w.1 w.2).choose_spec.choose
    obtain ⟨hb₀, hab₀⟩ := (hfrac w.1 w.2).choose_spec.choose_spec
    have hγb₀ : ι (γ b₀) ≠ 0 := hι0 fun h => hb₀ (γ.injective (h.trans γ.map_zero.symm))
    have hcross : a₀ * b = a * b₀ := hι (by
      rw [map_mul, map_mul, ← hab₀, ← hab]; ring)
    have hγcross : ι (γ a₀) * ι (γ b) = ι (γ a) * ι (γ b₀) := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hcross]
    change ι (γ a₀) * (ι (γ b₀))⁻¹ * ι (γ b) = ι (γ a)
    apply mul_right_cancel₀ hγb₀
    calc ι (γ a₀) * (ι (γ b₀))⁻¹ * ι (γ b) * ι (γ b₀)
        = (ι (γ a₀) * (ι (γ b₀))⁻¹ * ι (γ b₀)) * ι (γ b) := by ring
      _ = ι (γ a₀) * ι (γ b) := by rw [inv_mul_cancel_right₀ hγb₀]
      _ = ι (γ a) * ι (γ b₀) := hγcross
  have hmk_eq : ∀ (γ : R ≃+* R) (w : F) (a b : R), b ≠ 0 → w.1 * ι b = ι a →
      (mkMap γ w : Kamb) = ι (γ a) * (ι (γ b))⁻¹ := fun γ w a b hb hab => by
    have hγb : ι (γ b) ≠ 0 := hι0 fun h => hb (γ.injective (h.trans γ.map_zero.symm))
    exact (eq_div_iff hγb).mpr (hmk_spec γ w a b hb hab)
  refine ⟨{
    toFun := mkMap α
    invFun := mkMap α.symm
    left_inv := fun w => Subtype.ext (by
      obtain ⟨a, b, hb, hab⟩ := hfrac w.1 w.2
      have hαb : α b ≠ 0 := fun h => hb (α.injective (h.trans α.map_zero.symm))
      have h1 := hmk_spec α w a b hb hab
      have h2 := hmk_eq α.symm (mkMap α w) (α a) (α b) hαb h1
      rw [h2, α.symm_apply_apply, α.symm_apply_apply]
      exact ((eq_div_iff (hι0 hb)).mpr hab).symm)
    right_inv := fun w => Subtype.ext (by
      obtain ⟨a, b, hb, hab⟩ := hfrac w.1 w.2
      have hαb : α.symm b ≠ 0 := fun h => hb (α.symm.injective (h.trans α.symm.map_zero.symm))
      have h1 := hmk_spec α.symm w a b hb hab
      have h2 := hmk_eq α (mkMap α.symm w) (α.symm a) (α.symm b) hαb h1
      rw [h2, α.apply_symm_apply, α.apply_symm_apply]
      exact ((eq_div_iff (hι0 hb)).mpr hab).symm)
    map_mul' := fun x y => Subtype.ext (by
      obtain ⟨a₁, b₁, hb₁, h₁⟩ := hfrac x.1 x.2
      obtain ⟨a₂, b₂, hb₂, h₂⟩ := hfrac y.1 y.2
      have hxy : (x * y : F).1 * ι (b₁ * b₂) = ι (a₁ * a₂) := by
        change x.1 * y.1 * ι (b₁ * b₂) = ι (a₁ * a₂)
        rw [map_mul, map_mul]; linear_combination (y.1 * ι b₂) * h₁ + ι a₁ * h₂
      rw [hmk_eq α (x * y) _ _ (mul_ne_zero hb₁ hb₂) hxy]
      change _ = (mkMap α x : Kamb) * (mkMap α y : Kamb)
      rw [hmk_eq α x a₁ b₁ hb₁ h₁, hmk_eq α y a₂ b₂ hb₂ h₂,
        map_mul, map_mul, map_mul, map_mul, mul_inv]; ring)
    map_add' := fun x y => Subtype.ext (by
      obtain ⟨a₁, b₁, hb₁, h₁⟩ := hfrac x.1 x.2
      obtain ⟨a₂, b₂, hb₂, h₂⟩ := hfrac y.1 y.2
      have hxy : (x + y : F).1 * ι (b₁ * b₂) = ι (a₁ * b₂ + a₂ * b₁) := by
        change (x.1 + y.1) * ι (b₁ * b₂) = ι (a₁ * b₂ + a₂ * b₁)
        rw [map_mul, map_add, map_mul, map_mul]; linear_combination ι b₂ * h₁ + ι b₁ * h₂
      have hαb₁ : ι (α b₁) ≠ 0 := hι0 fun h => hb₁ (α.injective (h.trans α.map_zero.symm))
      have hαb₂ : ι (α b₂) ≠ 0 := hι0 fun h => hb₂ (α.injective (h.trans α.map_zero.symm))
      rw [hmk_eq α (x + y) _ _ (mul_ne_zero hb₁ hb₂) hxy]
      change _ = (mkMap α x : Kamb) + (mkMap α y : Kamb)
      rw [hmk_eq α x a₁ b₁ hb₁ h₁, hmk_eq α y a₂ b₂ hb₂ h₂,
        map_add, map_mul, map_mul, map_mul, map_add, map_mul, map_mul, map_mul]
      field_simp [hαb₁, hαb₂]) }, fun r => ?_⟩
  simpa using hmk_eq α ⟨ι r, Subfield.subset_closure ⟨r, rfl⟩⟩ r 1 one_ne_zero (by simp)

lemma extend_aut_relAlgClosure (F : Subfield Kamb) (α : F ≃+* F) :
    ∃ σ : relAlgClosure F ≃+* relAlgClosure F,
      ∀ x : F, (σ ⟨x.1, relAlgClosure_le_self F x.2⟩ : Kamb) = (α x : Kamb) := by
  classical
  have : IsAlgClosed (relAlgClosure F) := relAlgClosure_isAlgClosed F
  let incl : F →+* relAlgClosure F := Subfield.inclusion (relAlgClosure_le_self F)
  let algStd : Algebra F (relAlgClosure F) := incl.toAlgebra
  have halg : @Algebra.IsAlgebraic F (relAlgClosure F) _ _ algStd :=
    ⟨fun y => (isIntegral_subfield_of_le (relAlgClosure_le_self F) y.2).isAlgebraic⟩
  -- Extend `α` to `φ₀ : relAlgClosure F →+* Kamb` via `IsAlgClosed.lift`, then codRestrict
  obtain ⟨φ, hφ⟩ : ∃ φ : relAlgClosure F →+* relAlgClosure F,
      ∀ x : F, φ (incl x) = incl (α x) := by
    let _ : Algebra F (relAlgClosure F) := algStd
    have : Algebra.IsAlgebraic F (relAlgClosure F) := halg
    let algK : Algebra F Kamb := (F.subtype.comp α.toRingHom).toAlgebra
    have htfK : @Module.IsTorsionFree F Kamb _ _ algK.toModule := by
      let _ : Algebra F Kamb := algK; infer_instance
    let liftK : @AlgHom F (relAlgClosure F) Kamb _ _ _ algStd algK :=
      @IsAlgClosed.lift Kamb _ _ F _ _ (relAlgClosure F) _ _ algStd algK _ htfK halg
    have hcomm : ∀ x : F, liftK.toRingHom (incl x) = (α x : Kamb) := fun x => liftK.commutes x
    have hmem : ∀ y : relAlgClosure F, liftK.toRingHom y ∈ relAlgClosure F := fun y => by
      obtain ⟨Q, hQm, hQe⟩ := y.2
      refine ⟨Q.map α.toRingHom, hQm.map _, ?_⟩
      rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
      have hy0 : liftK.toRingHom (∑ i ∈ Finset.range (Q.natDegree + 1),
          incl (Q.coeff i) * y ^ i) = 0 := by
        have h0 : (∑ i ∈ Finset.range (Q.natDegree + 1), incl (Q.coeff i) * y ^ i) = 0 :=
          Subtype.ext (by
            rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
            rwa [Polynomial.eval₂_eq_sum_range] at hQe)
        rw [h0, map_zero]
      rw [← hy0, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hcomm]; rfl
    exact ⟨RingHom.codRestrict liftK.toRingHom (relAlgClosure F) hmem,
      fun x => Subtype.ext (hcomm x)⟩
  have hsurj : Function.Surjective φ := fun y => by
    let _ : Algebra F (relAlgClosure F) := algStd
    have hy : IsIntegral F y := isIntegral_subfield_of_le (relAlgClosure_le_self F) y.2
    let P : F[X] := minpoly F y
    have hPirr : Irreducible P := minpoly.irreducible hy
    let Q : F[X] := P.map α.symm.toRingHom
    have hQirr : Irreducible Q :=
      (MulEquiv.irreducible_iff (Polynomial.mapEquiv α.symm).toMulEquiv).mpr hPirr
    let P' : (relAlgClosure F)[X] := P.map incl
    let Q' : (relAlgClosure F)[X] := Q.map incl
    have hP'map : Q'.map φ = P' := by
      simp only [Q', P', Q, Polynomial.map_map]
      congr 1; ext x
      exact congrArg Subtype.val ((hφ (α.symm x)).trans (congrArg incl (α.apply_symm_apply x)))
    have hcard_eq : Q'.roots.toFinset.card = P'.roots.toFinset.card := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hQirr.separable.map),
        Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hPirr.separable.map),
        IsAlgClosed.card_roots_eq_natDegree, IsAlgClosed.card_roots_eq_natDegree,
        Polynomial.natDegree_map_eq_of_injective incl.injective,
        Polynomial.natDegree_map_eq_of_injective incl.injective,
        Polynomial.natDegree_map_eq_of_injective α.symm.injective]
    have hmaps : ∀ z ∈ Q'.roots.toFinset, φ z ∈ P'.roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hQirr.ne_zero),
        Polynomial.IsRoot] at hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hPirr.ne_zero),
        Polynomial.IsRoot]
      change Polynomial.eval (φ z) P' = 0
      rw [← hP'map, Polynomial.eval_map, Polynomial.eval₂_hom, hz, map_zero]
    let fFin : Q'.roots.toFinset → P'.roots.toFinset := fun z => ⟨φ z.1, hmaps z.1 z.2⟩
    have hfFin_inj : Function.Injective fFin := fun z₁ z₂ h =>
      Subtype.ext (φ.injective (congrArg Subtype.val h))
    have hfFin_surj : Function.Surjective fFin :=
      ((Fintype.bijective_iff_injective_and_card fFin).mpr
        ⟨hfFin_inj, by simp [hcard_eq]⟩).2
    have hy_mem : y ∈ P'.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hPirr.ne_zero),
        Polynomial.IsRoot, Polynomial.eval_map]
      exact minpoly.aeval F y
    obtain ⟨z, hz⟩ := hfFin_surj ⟨y, hy_mem⟩
    exact ⟨z.1, congrArg Subtype.val hz⟩
  exact ⟨RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩, fun x => congrArg Subtype.val (hφ x)⟩

lemma rename_vars_subset {S : Set Var} (f : Var → Var) (hf : ∀ v ∈ S, f v ∈ S)
    {p : Poly} (hp : (p.vars : Set Var) ⊆ S) :
    ((MvPolynomial.rename f p).vars : Set Var) ⊆ S := by
  refine Set.Subset.trans (MvPolynomial.vars_rename f p) ?_
  intro w hw
  rw [Finset.mem_coe, Finset.mem_image] at hw
  rcases hw with ⟨v, hv, rfl⟩
  exact hf v (hp hv)

lemma extend_aut_of_bij (S : Set Var) (e : S ≃ S) :
    ∃ σ : LSub S ≃+* LSub S,
      (∀ c : k0, (σ ⟨k0ToK c, ESub_le_LSub S (k0ToK_mem_ESub S c)⟩ : Kamb) = k0ToK c) ∧
      (∀ v : S, (σ ⟨xK v.1, ESub_le_LSub S (xK_mem_ESub v.2)⟩ : Kamb) = xK (e v).1) := by
  classical
  let eAll : Var ≃ Var :=
    { toFun := fun v => if hv : v ∈ S then (e ⟨v, hv⟩).1 else v
      invFun := fun v => if hv : v ∈ S then (e.symm ⟨v, hv⟩).1 else v
      left_inv := fun v => by
        by_cases hv : v ∈ S <;> simp [hv]
      right_inv := fun v => by
        by_cases hv : v ∈ S <;> simp [hv] }
  let pAut : Poly ≃ₐ[k0] Poly := MvPolynomial.renameEquiv k0 eAll
  have heAll : ∀ v ∈ S, eAll v ∈ S := fun v hv => by simp [eAll, dif_pos hv, (e ⟨v, hv⟩).2]
  have heAll_inv : ∀ v ∈ S, eAll.symm v ∈ S := fun v hv => by
    change (if h : v ∈ S then (e.symm ⟨v, h⟩).1 else v) ∈ S
    simp [dif_pos hv, (e.symm ⟨v, hv⟩).2]
  let spEquiv : SubPoly S ≃+* SubPoly S :=
    { toFun := fun a => ⟨pAut a.1,
        mem_subPoly_iff.mpr (rename_vars_subset eAll heAll (mem_subPoly_iff.mp a.2))⟩
      invFun := fun a => ⟨pAut.symm a.1,
        mem_subPoly_iff.mpr (rename_vars_subset eAll.symm heAll_inv (mem_subPoly_iff.mp a.2))⟩
      left_inv := fun a => Subtype.ext (pAut.symm_apply_apply a.1)
      right_inv := fun a => Subtype.ext (pAut.apply_symm_apply a.1)
      map_mul' := fun a b => Subtype.ext (map_mul pAut a.1 b.1)
      map_add' := fun a b => Subtype.ext (map_add pAut a.1 b.1) }
  obtain ⟨eAut, heAut⟩ :=
    extend_aut_subfieldClosure (subPolyToK S) (subPolyToK_injective S) spEquiv
  obtain ⟨σ, hσ⟩ := extend_aut_relAlgClosure (ESub S) eAut
  refine ⟨σ, fun c => ?_, fun v => ?_⟩
  · let a : SubPoly S := ⟨MvPolynomial.C c, mem_subPoly_iff.mpr (by simp [MvPolynomial.vars_C])⟩
    have h1 := (hσ ⟨subPolyToK S a, Subfield.subset_closure ⟨a, rfl⟩⟩).trans (heAut a)
    have h2 : subPolyToK S (spEquiv a) = k0ToK c := by
      change polyToK (MvPolynomial.rename eAll (MvPolynomial.C c)) = polyToK (MvPolynomial.C c)
      rw [MvPolynomial.rename_C]
    exact h1.trans h2
  · let a : SubPoly S := ⟨MvPolynomial.X v.1,
      mem_subPoly_iff.mpr (by simp [MvPolynomial.vars_X, v.2])⟩
    have h1 := (hσ ⟨subPolyToK S a, Subfield.subset_closure ⟨a, rfl⟩⟩).trans (heAut a)
    have h2 : subPolyToK S (spEquiv a) = xK (e v).1 := by
      change polyToK (MvPolynomial.rename eAll (MvPolynomial.X v.1)) = xK (e v).1
      rw [MvPolynomial.rename_X]; simp [eAll, v.2, xK]
    exact h1.trans h2

def subfieldCongr {F₁ F₂ : Subfield Kamb} (h : ∀ x, x ∈ F₁ ↔ x ∈ F₂) : F₁ ≃+* F₂ where
  toFun x := ⟨x.1, (h x.1).mp x.2⟩
  invFun x := ⟨x.1, (h x.1).mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

lemma relAlgClosure_adjoin_disjoint (S Z : Set Var) (x : Kamb) :
    x ∈ relAlgClosure (Subfield.closure
      (Set.range (MvPolynomial.eval₂Hom (LSub S).subtype (fun z : Z => xK z.1)))) ↔
    x ∈ LSub (S ∪ Z) := by
  let f : Z → Kamb := fun z => xK z.1
  let ev : MvPolynomial Z (LSub S) →+* Kamb := MvPolynomial.eval₂Hom (LSub S).subtype f
  let F : Subfield Kamb := Subfield.closure (Set.range ev)
  suffices hF_rel : relAlgClosure F = LSub (S ∪ Z) by exact SetLike.ext_iff.mp hF_rel x
  have hmemC : ∀ y (hy : y ∈ LSub S), y ∈ F := fun y hy =>
    Subfield.subset_closure ⟨MvPolynomial.C ⟨y, hy⟩,
      MvPolynomial.eval₂Hom_C (LSub S).subtype f ⟨y, hy⟩⟩
  have hmemX : ∀ z (hz : z ∈ Z), xK z ∈ F := fun z hz =>
    Subfield.subset_closure ⟨MvPolynomial.X ⟨z, hz⟩,
      MvPolynomial.eval₂Hom_X' (LSub S).subtype f ⟨z, hz⟩⟩
  have hE_le_F : ESub (S ∪ Z) ≤ F := by
    rw [ESub, Subfield.closure_le]
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    change polyToK p ∈ F
    induction hp using Algebra.adjoin_induction with
    | mem u hu =>
      rcases hu with ⟨v, hvS | hvZ, rfl⟩
      · exact hmemC (xK v) (ESub_le_LSub S (xK_mem_ESub hvS))
      · exact hmemX v hvZ
    | algebraMap c => exact hmemC (k0ToK c) (ESub_le_LSub S (k0ToK_mem_ESub S c))
    | add p q _ _ ihp ihq => rw [map_add]; exact F.add_mem ihp ihq
    | mul p q _ _ ihp ihq => rw [map_mul]; exact F.mul_mem ihp ihq
  have hF_le_L : F ≤ LSub (S ∪ Z) := by
    rw [Subfield.closure_le]
    rintro _ ⟨a, rfl⟩
    induction a using MvPolynomial.induction_on with
    | C c =>
      have hc : ev (MvPolynomial.C c) = c.1 := MvPolynomial.eval₂Hom_C (LSub S).subtype f c
      rw [hc]; exact LSub_mono Set.subset_union_left c.2
    | add p q ihp ihq => rw [map_add]; exact (LSub (S ∪ Z)).add_mem ihp ihq
    | mul_X p z ihp =>
      rw [map_mul]
      refine (LSub (S ∪ Z)).mul_mem ihp ?_
      have hz : ev (MvPolynomial.X z) = xK z.1 := MvPolynomial.eval₂Hom_X' (LSub S).subtype f z
      rw [hz]; exact ESub_le_LSub _ (xK_mem_ESub (Set.mem_union_right S z.2))
  refine le_antisymm ?_ (relAlgClosure_mono hE_le_F)
  calc relAlgClosure F ≤ relAlgClosure (LSub (S ∪ Z)) := relAlgClosure_mono hF_le_L
    _ = LSub (S ∪ Z) := relAlgClosure_idem (ESub (S ∪ Z))

noncomputable def mvPolySemiEquiv {A B : Type*} [CommSemiring B] (σ : B ≃+* B) (e : A ≃ A) :
    MvPolynomial A B ≃+* MvPolynomial A B :=
  (MvPolynomial.mapEquiv A σ).trans (MvPolynomial.renameEquiv B e).toRingEquiv

lemma mvPolySemiEquiv_C {A B : Type*} [CommSemiring B] (σ : B ≃+* B) (e : A ≃ A) (b : B) :
    mvPolySemiEquiv σ e (MvPolynomial.C b) = MvPolynomial.C (σ b) := by
  simp [mvPolySemiEquiv]

lemma mvPolySemiEquiv_X {A B : Type*} [CommSemiring B] (σ : B ≃+* B) (e : A ≃ A) (a : A) :
    mvPolySemiEquiv σ e (MvPolynomial.X a) = MvPolynomial.X (e a) := by
  simp [mvPolySemiEquiv]

lemma extend_aut_subfieldClosure_rel {R : Type*} [CommRing R] [IsDomain R] (f : R →+* Kamb)
    (hf : Function.Injective f) (α : R ≃+* R) {G : Subfield Kamb}
    (hrel : ∀ x, x ∈ relAlgClosure (Subfield.closure (Set.range f)) ↔ x ∈ G) :
    ∃ σ : G ≃+* G, ∀ (r : R) (hr : f r ∈ G),
      (σ ⟨f r, hr⟩ : Kamb) = f (α r) := by
  obtain ⟨fAut, hfAut⟩ := extend_aut_subfieldClosure f hf α
  obtain ⟨σ', hσ'⟩ := extend_aut_relAlgClosure (Subfield.closure (Set.range f)) fAut
  let eqSub := subfieldCongr hrel
  exact ⟨eqSub.symm.trans (σ'.trans eqSub),
    fun r _ => (hσ' ⟨f r, Subfield.subset_closure ⟨r, rfl⟩⟩).trans (hfAut r)⟩

lemma eval₂Hom_subtype_injective {S Z : Set Var} (hdisj : Disjoint S Z) :
    Function.Injective (MvPolynomial.eval₂Hom (LSub S).subtype (fun z : Z => xK z.1)) := by
  let f : Z → Kamb := fun z => xK z.1
  let ev : MvPolynomial Z (LSub S) →+* Kamb := MvPolynomial.eval₂Hom (LSub S).subtype f
  have hinj := algebraicIndependent_iff_injective_aeval.mp (algIndep_LSub_of_disjoint hdisj)
  have heq : ∀ p : MvPolynomial Z (LSub S), MvPolynomial.aeval (R := LSub S) f p = ev p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      exact (MvPolynomial.aeval_C f c).trans
        (MvPolynomial.eval₂Hom_C (LSub S).subtype f c).symm
    | add p q ihp ihq => rw [map_add, map_add, ihp, ihq]
    | mul_X p z ihp =>
      rw [map_mul, map_mul, ihp, MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X']
  exact fun p q h => hinj ((heq p).trans (h.trans (heq q).symm))

lemma extend_aut_disjoint {S Z : Set Var} (hdisj : Disjoint S Z)
    (σ₀ : LSub S ≃+* LSub S) (eZ : Z ≃ Z) :
    ∃ σ : LSub (S ∪ Z) ≃+* LSub (S ∪ Z),
      (∀ x : LSub S,
        (σ ⟨x.1, LSub_mono Set.subset_union_left x.2⟩ : Kamb) = (σ₀ x : Kamb)) ∧
      (∀ z : Z,
        (σ ⟨xK z.1, ESub_le_LSub _ (xK_mem_ESub (Set.mem_union_right S z.2))⟩ : Kamb) =
          xK (eZ z).1) := by
  obtain ⟨σ, hσ⟩ := extend_aut_subfieldClosure_rel
    (MvPolynomial.eval₂Hom (LSub S).subtype (fun z : Z => xK z.1))
    (eval₂Hom_subtype_injective hdisj) (mvPolySemiEquiv σ₀ eZ)
    (relAlgClosure_adjoin_disjoint S Z)
  refine ⟨σ, fun x => ?_, fun z => ?_⟩
  · have hC := MvPolynomial.eval₂Hom_C (LSub S).subtype (fun z : Z => xK z.1)
    have hmem : MvPolynomial.eval₂Hom (LSub S).subtype (fun z : Z => xK z.1) (MvPolynomial.C x) ∈
        LSub (S ∪ Z) := (hC x).symm ▸ LSub_mono Set.subset_union_left x.2
    have h0 : (σ ⟨x.1, LSub_mono Set.subset_union_left x.2⟩ : Kamb) = (σ ⟨_, hmem⟩ : Kamb) :=
      congrArg (fun t => (σ t : Kamb)) (Subtype.ext (hC x).symm)
    exact h0.trans ((hσ (MvPolynomial.C x) hmem).trans
      ((congrArg _ (mvPolySemiEquiv_C σ₀ eZ x)).trans (hC (σ₀ x))))
  · have hX := MvPolynomial.eval₂Hom_X' (LSub S).subtype (fun z : Z => xK z.1)
    have hzmem : xK z.1 ∈ LSub (S ∪ Z) :=
      ESub_le_LSub _ (xK_mem_ESub (Set.mem_union_right S z.2))
    have hmem : MvPolynomial.eval₂Hom (LSub S).subtype (fun z : Z => xK z.1) (MvPolynomial.X z) ∈
        LSub (S ∪ Z) := (hX z).symm ▸ hzmem
    have h0 : (σ ⟨xK z.1, hzmem⟩ : Kamb) = (σ ⟨_, hmem⟩ : Kamb) :=
      congrArg (fun t => (σ t : Kamb)) (Subtype.ext (hX z).symm)
    exact h0.trans ((hσ (MvPolynomial.X z) hmem).trans
      ((congrArg _ (mvPolySemiEquiv_X σ₀ eZ z)).trans (hX (eZ z))))

lemma aut_mem_LSub_image {U : Set Var} (σ : LSub U ≃+* LSub U) (e : Var → Var)
    (hk0 : ∀ c : k0, (σ ⟨k0ToK c, ESub_le_LSub U (k0ToK_mem_ESub U c)⟩ : Kamb) = k0ToK c)
    (hxK : ∀ v (hv : v ∈ U),
      (σ ⟨xK v, ESub_le_LSub U (xK_mem_ESub hv)⟩ : Kamb) = xK (e v))
    {R : Set Var} (hRU : R ⊆ U) {x : LSub U} (hx : (x : Kamb) ∈ LSub R) :
    (σ x : Kamb) ∈ LSub (e '' R) := by
  obtain ⟨P, hP0, hPvars, hPeval⟩ := exists_poly_eval_of_mem_LSub hx
  let pMap : Poly →ₐ[k0] Poly := MvPolynomial.rename e
  have hp_mem : ∀ p : Poly, (p.vars : Set Var) ⊆ R → polyToK p ∈ LSub U := fun p hp =>
    ESub_le_LSub U (polyToK_mem_ESub (Set.Subset.trans hp hRU))
  have hp_comm : ∀ (p : Poly) (hp : p ∈ SubPoly U),
      (σ ⟨polyToK p, ESub_le_LSub U (polyToK_mem_ESub (mem_subPoly_iff.mp hp))⟩ :
        Kamb) = polyToK (pMap p) := by
    intro p hp
    induction hp using Algebra.adjoin_induction with
    | mem u hu =>
      rcases hu with ⟨v, hvU, rfl⟩
      simpa [pMap, xK] using hxK v hvU
    | algebraMap c =>
      simpa [pMap, k0ToK, MvPolynomial.algebraMap_eq] using hk0 c
    | add q₁ q₂ hq₁ hq₂ ih₁ ih₂ =>
      have h1 : polyToK q₁ ∈ LSub U := ESub_le_LSub U (polyToK_mem_ESub (mem_subPoly_iff.mp hq₁))
      have h2 : polyToK q₂ ∈ LSub U := ESub_le_LSub U (polyToK_mem_ESub (mem_subPoly_iff.mp hq₂))
      have h12 : polyToK (q₁ + q₂) ∈ LSub U :=
        ESub_le_LSub U (polyToK_mem_ESub (mem_subPoly_iff.mp (Subalgebra.add_mem _ hq₁ hq₂)))
      have heq : (⟨polyToK (q₁ + q₂), h12⟩ : LSub U) = ⟨polyToK q₁, h1⟩ + ⟨polyToK q₂, h2⟩ :=
        Subtype.ext (map_add polyToK q₁ q₂)
      rw [heq, map_add, AddMemClass.coe_add, ih₁, ih₂, map_add, map_add]
    | mul q₁ q₂ hq₁ hq₂ ih₁ ih₂ =>
      have h1 : polyToK q₁ ∈ LSub U := ESub_le_LSub U (polyToK_mem_ESub (mem_subPoly_iff.mp hq₁))
      have h2 : polyToK q₂ ∈ LSub U := ESub_le_LSub U (polyToK_mem_ESub (mem_subPoly_iff.mp hq₂))
      have h12 : polyToK (q₁ * q₂) ∈ LSub U :=
        ESub_le_LSub U (polyToK_mem_ESub (mem_subPoly_iff.mp (Subalgebra.mul_mem _ hq₁ hq₂)))
      have heq : (⟨polyToK (q₁ * q₂), h12⟩ : LSub U) = ⟨polyToK q₁, h1⟩ * ⟨polyToK q₂, h2⟩ :=
        Subtype.ext (map_mul polyToK q₁ q₂)
      rw [heq, map_mul, MulMemClass.coe_mul, ih₁, ih₂, map_mul, map_mul]
  let P' : Poly[X] := P.map pMap.toRingHom
  refine mem_LSub_of_poly_eval P' ?_ ?_ ?_
  · obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.mpr
      (fun h => hP0 (Polynomial.support_eq_empty.mp h))
    intro h0
    have hc0 : pMap (P.coeff n) = 0 := by
      simpa [P'] using congrArg (fun q : Poly[X] => q.coeff n) h0
    have hcomm := hp_comm (P.coeff n) (mem_subPoly_iff.mpr (Set.Subset.trans (hPvars n) hRU))
    rw [hc0, map_zero] at hcomm
    have hsub0 : (⟨polyToK (P.coeff n), hp_mem _ (hPvars n)⟩ : LSub U) = 0 :=
      σ.injective (Subtype.ext (hcomm.trans (by rw [map_zero]; rfl)))
    exact Polynomial.mem_support_iff.mp hn (polyToK_eq_zero.mp (congrArg Subtype.val hsub0))
  · intro n
    simp only [P', Polynomial.coeff_map]
    refine Set.Subset.trans (MvPolynomial.vars_rename e (P.coeff n)) ?_
    rw [Finset.coe_image]; exact Set.image_mono (hPvars n)
  · rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
    let sumElem : LSub U := ∑ n ∈ Finset.range (P.natDegree + 1),
      (⟨polyToK (P.coeff n), hp_mem _ (hPvars n)⟩ : LSub U) * x ^ n
    have hsum0 : sumElem = 0 := Subtype.ext (by
      simp only [sumElem, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
        SubmonoidClass.coe_pow]
      rwa [← Polynomial.eval₂_eq_sum_range])
    have hσsum : (σ sumElem : Kamb) = 0 := by rw [hsum0, map_zero]; rfl
    rw [← hσsum]
    simp only [sumElem, map_sum, map_mul, map_pow, AddSubmonoidClass.coe_finsetSum,
      MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hp_comm (P.coeff n) (mem_subPoly_iff.mpr (Set.Subset.trans (hPvars n) hRU))]
    rfl

/-! ### Generic matrix with prescribed column 0 -/

noncomputable def genericMat {m : ℕ} (v : Fin (m + 1) → Kamb)
    (y : Fin (m + 1) × Fin m → Var) : Matrix (Fin (m + 1)) (Fin (m + 1)) Kamb :=
  fun i j => Fin.cases (v i) (fun j' => xK (y (i, j'))) j

lemma genericMat_det_ne_zero {m : ℕ} {S Z : Set Var} (hdisj : Disjoint S Z)
    {v : Fin (m + 1) → Kamb} (hvS : ∀ i, v i ∈ LSub S) (hv0 : v ≠ 0)
    {y : Fin (m + 1) × Fin m → Var} (hyZ : ∀ p, y p ∈ Z) (hy_inj : Function.Injective y) :
    (genericMat v y).det ≠ 0 := by
  have hex : ∃ i₀ : Fin (m + 1), v i₀ ≠ 0 := by
    by_contra hall; apply hv0; ext i; exact Classical.not_not.mp fun h => hall ⟨i, h⟩
  obtain ⟨i₀, hi₀⟩ := hex
  let Mpoly : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial Z (LSub S)) :=
    fun i j => Fin.cases (MvPolynomial.C ⟨v i, hvS i⟩)
      (fun j' => MvPolynomial.X ⟨y (i, j'), hyZ (i, j')⟩) j
  let ev : MvPolynomial Z (LSub S) →+* Kamb :=
    (MvPolynomial.aeval (fun z : Z => xK z.1)).toRingHom
  have hmap : ev.mapMatrix Mpoly = genericMat v y := by
    ext i j; cases j using Fin.cases with
    | zero =>
      change ev (MvPolynomial.C ⟨v i, hvS i⟩) = v i
      simp [ev]; rfl
    | succ j' =>
      change ev (MvPolynomial.X ⟨y (i, j'), hyZ (i, j')⟩) = xK (y (i, j'))
      simp [ev]
  intro hdet0
  have hdet_ev : ev Mpoly.det = 0 := by rw [RingHom.map_det, hmap, hdet0]
  have hdet_poly : Mpoly.det = 0 :=
    algebraicIndependent_iff.mp (algIndep_LSub_of_disjoint hdisj) Mpoly.det hdet_ev
  -- Specialize variables so columns 1..m are the basis vectors skipping i₀
  classical
  let assign : Z → LSub S := fun z =>
    if h : ∃ p : Fin (m + 1) × Fin m, (⟨y p, hyZ p⟩ : Z) = z then
      if h.choose.1 = i₀.succAbove h.choose.2 then 1 else 0
    else 0
  let spec : MvPolynomial Z (LSub S) →+* LSub S := MvPolynomial.eval assign
  have hspec_y : ∀ i (j' : Fin m),
      spec (MvPolynomial.X ⟨y (i, j'), hyZ (i, j')⟩) =
        if i = i₀.succAbove j' then 1 else 0 := by
    intro i j'
    simp only [spec, MvPolynomial.eval_X, assign]
    have hex' : ∃ p : Fin (m + 1) × Fin m, (⟨y p, hyZ p⟩ : Z) = ⟨y (i, j'), hyZ (i, j')⟩ :=
      ⟨(i, j'), rfl⟩
    rw [dif_pos hex']
    have hp : hex'.choose = (i, j') := hy_inj (congrArg Subtype.val hex'.choose_spec)
    rw [hp]
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) (LSub S) := spec.mapMatrix Mpoly
  have hNdet0 : N.det = 0 := by rw [← RingHom.map_det, hdet_poly, map_zero]
  have hrow : ∀ j' : Fin m, N i₀ j'.succ = 0 := fun j' => by
    change spec (MvPolynomial.X ⟨y (i₀, j'), hyZ (i₀, j')⟩) = 0
    rw [hspec_y, if_neg (Fin.succAbove_ne i₀ j').symm]
  have hsub : N.submatrix i₀.succAbove Fin.succ = 1 := by
    ext a b
    have hL : N.submatrix i₀.succAbove Fin.succ a b =
        spec (MvPolynomial.X ⟨y (i₀.succAbove a, b), hyZ (i₀.succAbove a, b)⟩) := rfl
    rw [hL, hspec_y]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg (fun h => hab (Fin.succAbove_right_injective h)), Matrix.one_apply, if_neg hab]
  rw [Matrix.det_succ_row N i₀, Fin.sum_univ_succ] at hNdet0
  have htail : ∑ j' : Fin m, (-1 : LSub S) ^ (i₀ + j'.succ : ℕ) * N i₀ j'.succ *
      (N.submatrix i₀.succAbove j'.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun j' _ => by rw [hrow j', mul_zero, zero_mul]
  rw [htail, add_zero, Fin.succAbove_zero, hsub, Matrix.det_one, mul_one] at hNdet0
  have hN0 : N i₀ 0 = ⟨v i₀, hvS i₀⟩ := by
    change spec (MvPolynomial.C ⟨v i₀, hvS i₀⟩) = ⟨v i₀, hvS i₀⟩
    exact MvPolynomial.eval_C _
  rw [hN0] at hNdet0
  have hsign : (-1 : LSub S) ^ (i₀ + (0 : Fin (m + 1)) : ℕ) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hvi0 : (⟨v i₀, hvS i₀⟩ : LSub S) = 0 := (mul_eq_zero.mp hNdet0).resolve_left hsign
  exact hi₀ (congrArg Subtype.val hvi0)

lemma genericMat_collinear_step {m : ℕ} (hm : 0 < m) {T Z : Set Var} (hdisj : Disjoint T Z)
    {v w z' : Fin (m + 1) → Kamb}
    (hvT : ∀ i, v i ∈ LSub T) (hwT : ∀ i, w i ∈ LSub T) (hz'T : ∀ i, z' i ∈ LSub T)
    (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hz'0 : z' ≠ 0)
    {y : Fin (m + 1) × Fin m → Var} (hyZ : ∀ p, y p ∈ Z) (hy_inj : Function.Injective y)
    {c : Kamb} (hcol : (genericMat v y).mulVec z' = c • w) :
    (∀ j' : Fin m, z' j'.succ = 0) ∧ ∃ u : Kamb, u ≠ 0 ∧ u • v = w := by
  have hexw : ∃ i₀, w i₀ ≠ 0 := by
    by_contra hall; apply hw0; ext i; exact Classical.not_not.mp fun h => hall ⟨i, h⟩
  obtain ⟨i₀, hi₀⟩ := hexw
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin (m + 1), i₁ ≠ i₀ := by
    by_cases h0 : i₀ = ⟨0, Nat.succ_pos m⟩
    · exact ⟨⟨1, Nat.succ_lt_succ hm⟩, fun h => by simp [h0, Fin.ext_iff] at h⟩
    · exact ⟨⟨0, Nat.succ_pos m⟩, Ne.symm h0⟩
  have hrow : ∀ i, (genericMat v y).mulVec z' i =
      v i * z' 0 + ∑ j' : Fin m, z' j'.succ * xK (y (i, j')) := fun i => by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, genericMat, Fin.cases_zero,
      Fin.cases_succ, mul_comm (xK _)]
  have hc_eq : (genericMat v y).mulVec z' i₀ = c * w i₀ := congrFun hcol i₀
  have hi₁_eq : (genericMat v y).mulVec z' i₁ = c * w i₁ := congrFun hcol i₁
  have hcross : w i₀ * (genericMat v y).mulVec z' i₁ -
      w i₁ * (genericMat v y).mulVec z' i₀ = 0 := by
    rw [hc_eq, hi₁_eq]; ring
  rw [hrow i₁, hrow i₀] at hcross
  let linRow (i : Fin (m + 1)) : MvPolynomial Z (LSub T) :=
    MvPolynomial.C ⟨v i * z' 0, (LSub T).mul_mem (hvT i) (hz'T 0)⟩ +
      ∑ j' : Fin m, MvPolynomial.C ⟨z' j'.succ, hz'T j'.succ⟩ *
        MvPolynomial.X ⟨y (i, j'), hyZ (i, j')⟩
  let Q : MvPolynomial Z (LSub T) :=
    MvPolynomial.C ⟨w i₀, hwT i₀⟩ * linRow i₁ - MvPolynomial.C ⟨w i₁, hwT i₁⟩ * linRow i₀
  have hQev : MvPolynomial.aeval (fun z : Z => xK z.1) Q = 0 := by
    simp only [Q, linRow, map_sub, map_mul, map_add, map_sum, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X]
    exact hcross
  have hQ0 : Q = 0 :=
    algebraicIndependent_iff.mp (algIndep_LSub_of_disjoint hdisj) Q hQev
  have hzj : ∀ j' : Fin m, z' j'.succ = 0 := fun j' => by
    classical
    let mon : Z →₀ ℕ := Finsupp.single ⟨y (i₁, j'), hyZ (i₁, j')⟩ 1
    have hmon0 : ((MvPolynomial.coeff mon Q : LSub T) : Kamb) = 0 := by
      rw [hQ0, MvPolynomial.coeff_zero]; rfl
    have hne_mon : ∀ i (k : Fin m),
        (⟨y (i, k), hyZ (i, k)⟩ : Z) = ⟨y (i₁, j'), hyZ (i₁, j')⟩ ↔ i = i₁ ∧ k = j' := by
      intro i k
      exact ⟨fun h => Prod.mk.inj (hy_inj (congrArg Subtype.val h)),
        by rintro ⟨rfl, rfl⟩; rfl⟩
    have h0mon : (0 : Z →₀ ℕ) ≠ mon := fun h => one_ne_zero (by
      have := Finsupp.ext_iff.mp h.symm ⟨y (i₁, j'), hyZ (i₁, j')⟩
      rwa [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at this)
    have hlin_c : ∀ i, ((MvPolynomial.coeff mon (linRow i) : LSub T) : Kamb) =
        if i = i₁ then z' j'.succ else 0 := by
      intro i
      simp only [linRow, MvPolynomial.coeff_add, MvPolynomial.coeff_C, h0mon, if_false, zero_add,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        AddSubmonoidClass.coe_finsetSum]
      have hterm : ∀ k : Fin m,
          ((⟨z' k.succ, hz'T k.succ⟩ *
            if Finsupp.single (⟨y (i, k), hyZ (i, k)⟩ : Z) 1 = mon then (1 : LSub T) else 0 :
              LSub T) : Kamb) = if i = i₁ ∧ k = j' then z' k.succ else 0 := fun k => by
        by_cases hik : i = i₁ ∧ k = j'
        · rcases hik with ⟨rfl, rfl⟩; simp [mon]
        · have hne : Finsupp.single (⟨y (i, k), hyZ (i, k)⟩ : Z) 1 ≠ mon := fun hs =>
            hik ((hne_mon i k).mp ((Finsupp.single_eq_single_iff _ _ _ _).mp hs
              |>.resolve_right (fun h => one_ne_zero h.1)).1)
          rw [if_neg hne, if_neg hik, mul_zero]; rfl
      simp_rw [hterm]
      by_cases hi : i = i₁
      · subst hi
        rw [if_pos rfl, Finset.sum_eq_single j'
          (fun k _ hk => if_neg (fun h => hk h.2)) (fun h => absurd (Finset.mem_univ _) h),
          if_pos ⟨rfl, rfl⟩]
      · rw [if_neg hi]; exact Finset.sum_eq_zero fun k _ => if_neg fun h => hi h.1
    have hQc : ((MvPolynomial.coeff mon Q : LSub T) : Kamb) = w i₀ * z' j'.succ := by
      simp only [Q, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul]
      change w i₀ * ((MvPolynomial.coeff mon (linRow i₁) : LSub T) : Kamb) -
        w i₁ * ((MvPolynomial.coeff mon (linRow i₀) : LSub T) : Kamb) = _
      rw [hlin_c, hlin_c, if_pos rfl, if_neg hi₁.symm, mul_zero, sub_zero]
    rw [hQc] at hmon0
    exact (mul_eq_zero.mp hmon0).resolve_left hi₀
  refine ⟨hzj, ?_⟩
  have hz0 : z' 0 ≠ 0 := fun h0 => hz'0 (by
    ext j; cases j using Fin.cases with
    | zero => exact h0
    | succ j' => exact hzj j')
  have hmul0 : (genericMat v y).mulVec z' = z' 0 • v := by
    ext i; rw [hrow i, Finset.sum_eq_zero fun j' _ => by rw [hzj j', zero_mul], add_zero,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hmul0] at hcol
  have hc0 : c ≠ 0 := fun h0 => by
    rw [h0, zero_smul] at hcol
    exact hv0 ((smul_eq_zero.mp hcol).resolve_left hz0)
  refine ⟨c⁻¹ * z' 0, mul_ne_zero (inv_ne_zero hc0) hz0, ?_⟩
  rw [mul_smul, hcol, inv_smul_smul₀ hc0]

end Mo509040Field

namespace Mo509040Free

abbrev FG (n : ℕ) : Type := FreeGroup (Fin n)

def inlFG {n : ℕ} : FG n →* FG (n + 1) :=
  FreeGroup.lift (fun i => FreeGroup.of i.castSucc)

def hSigned (n : ℕ) (b : Bool) : FG (n + 1) :=
  FreeGroup.mk [(Fin.last n, b)]

lemma hSigned_inv (n : ℕ) (b : Bool) : (hSigned n b)⁻¹ = hSigned n (!b) := by
  cases b <;> rfl

lemma mk_single_mul {α : Type*} (a : α × Bool) (ws : List (α × Bool)) :
    FreeGroup.mk (a :: ws) = FreeGroup.mk [a] * FreeGroup.mk ws := by
  change FreeGroup.mk ([a] ++ ws) = FreeGroup.mk [a] * FreeGroup.mk ws
  exact FreeGroup.mul_mk.symm

lemma mk_single_inv {α : Type*} (a : α × Bool) :
    (FreeGroup.mk [a])⁻¹ = FreeGroup.mk [(a.1, !a.2)] := by
  rcases a with ⟨i, _ | _⟩ <;> rfl

lemma mk_single_mul_inv {α : Type*} (a : α × Bool) :
    FreeGroup.mk [a] * FreeGroup.mk [(a.1, !a.2)] = 1 := by
  rw [← mk_single_inv, mul_inv_cancel]

lemma mk_inv_mul_single {α : Type*} (a : α × Bool) :
    FreeGroup.mk [(a.1, !a.2)] * FreeGroup.mk [a] = 1 := by
  rw [← mk_single_inv, inv_mul_cancel]

def isCancelPair {α : Type*} (p q : α × Bool) : Prop :=
  p.1 = q.1 ∧ p.2 = !q.2

lemma isCancelPair_symm {α : Type*} {p q : α × Bool} (h : isCancelPair p q) :
    isCancelPair q p :=
  ⟨h.1.symm, by rw [h.2, Bool.not_not]⟩

instance {α : Type*} [DecidableEq α] (p q : α × Bool) : Decidable (isCancelPair p q) :=
  inferInstanceAs (Decidable (_ ∧ _))

lemma inlFG_mk_single {n : ℕ} (i : Fin n) (b : Bool) :
    inlFG (FreeGroup.mk [(i, b)]) = FreeGroup.mk [(i.castSucc, b)] := by
  cases b
  · have h1 : (FreeGroup.mk [(i, false)] : FG n) = (FreeGroup.of i)⁻¹ := rfl
    rw [h1, map_inv, inlFG, FreeGroup.lift_apply_of]; rfl
  · exact FreeGroup.lift_apply_of (f := fun j : Fin n => FreeGroup.of j.castSucc)

lemma red_step_decomp {α : Type*} {w l' : List (α × Bool)} (h : FreeGroup.Red.Step w l') :
    ∃ (L₁ L₂ : List (α × Bool)) (x : α) (c : Bool),
      w = L₁ ++ (x, c) :: (x, !c) :: L₂ ∧ l' = L₁ ++ L₂ := by
  cases h with
  | @not L₁ L₂ x c => exact ⟨L₁, L₂, x, c, rfl, rfl⟩

lemma isReduced_iff_adj {α : Type*} [DecidableEq α] (w : List (α × Bool)) :
    FreeGroup.IsReduced w ↔ w.IsChain (fun p q => ¬ isCancelPair p q) := by
  rw [FreeGroup.isReduced_iff_not_step]
  induction w with
  | nil =>
    simp only [List.IsChain.nil, iff_true]
    intro l' hs
    rcases red_step_decomp hs with ⟨L₁, L₂, x, c, hw, _⟩
    have := congrArg List.length hw; simp at this
  | cons a ws ih =>
    rcases ws with _ | ⟨b, rest⟩
    · simp only [List.IsChain.singleton, iff_true]
      intro l' hs
      rcases red_step_decomp hs with ⟨L₁, L₂, x, c, hw, _⟩
      have := congrArg List.length hw; simp at this; omega
    · rw [List.isChain_cons_cons, ← ih]
      constructor
      · intro h
        refine ⟨fun hc => ?_, fun l' hstep => h (a :: l') (FreeGroup.Red.Step.cons hstep)⟩
        have hb : b = (a.1, !a.2) := Prod.ext hc.1.symm (by rw [hc.2, Bool.not_not])
        rw [hb] at h
        exact h rest FreeGroup.Red.Step.cons_not
      · rintro ⟨hnot, htail⟩ l' hstep
        rcases red_step_decomp hstep with ⟨_ | ⟨u, L₁⟩, L₂, x, c, hw, rfl⟩
        · simp only [List.nil_append, List.cons.injEq] at hw
          rcases hw with ⟨rfl, rfl, rfl⟩
          exact hnot ⟨rfl, by simp⟩
        · simp only [List.cons_append, List.cons.injEq] at hw
          rcases hw with ⟨rfl, htail_eq⟩
          exact htail (L₁ ++ L₂) (htail_eq ▸ FreeGroup.Red.Step.not)

lemma reduce_eq_of_isReduced {α : Type*} [DecidableEq α] {w : List (α × Bool)}
    (hw : FreeGroup.IsReduced w) : FreeGroup.reduce w = w := by
  have hred : FreeGroup.Red w (FreeGroup.reduce w) := FreeGroup.reduce.red
  rw [FreeGroup.isReduced_iff_not_step] at hw
  cases Relation.ReflTransGen.cases_head hred with
  | inl heq => exact heq.symm
  | inr hex => rcases hex with ⟨y, hstep, _⟩; exact absurd hstep (hw y)

lemma toWord_mk_of_isReduced {α : Type*} [DecidableEq α] {w : List (α × Bool)}
    (hw : FreeGroup.IsReduced w) : (FreeGroup.mk w).toWord = w := by
  rw [FreeGroup.toWord_mk, reduce_eq_of_isReduced hw]

lemma isReduced_single {α : Type*} [DecidableEq α] (a : α × Bool) :
    FreeGroup.IsReduced [a] :=
  (isReduced_iff_adj [a]).mpr (List.IsChain.singleton a)

lemma isReduced_append_of_boundary {α : Type*} [DecidableEq α] {w₁ w₂ : List (α × Bool)}
    (h₁ : FreeGroup.IsReduced w₁) (h₂ : FreeGroup.IsReduced w₂)
    (hb : ∀ p ∈ w₁.getLast?, ∀ q ∈ w₂.head?, ¬ isCancelPair p q) :
    FreeGroup.IsReduced (w₁ ++ w₂) := by
  rw [isReduced_iff_adj] at h₁ h₂ ⊢
  exact h₁.append h₂ hb

lemma toWord_mul_of_boundary {α : Type*} [DecidableEq α] {u₁ u₂ : FreeGroup α}
    (hb : ∀ p ∈ u₁.toWord.getLast?, ∀ q ∈ u₂.toWord.head?, ¬ isCancelPair p q) :
    (u₁ * u₂).toWord = u₁.toWord ++ u₂.toWord := by
  have heq : u₁ * u₂ = FreeGroup.mk (u₁.toWord ++ u₂.toWord) := by
    rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord, FreeGroup.mk_toWord]
  rw [heq]
  exact toWord_mk_of_isReduced
    (isReduced_append_of_boundary u₁.isReduced_toWord u₂.isReduced_toWord hb)

lemma ne_nil_of_head?_mem {α : Type*} {l : List α} {x : α} (h : x ∈ l.head?) : l ≠ [] := by
  rintro rfl; simp at h

lemma ne_nil_of_getLast?_mem {α : Type*} {l : List α} {x : α} (h : x ∈ l.getLast?) : l ≠ [] := by
  rintro rfl; simp at h

lemma toWord_hSigned (n : ℕ) (b : Bool) : (hSigned n b).toWord = [(Fin.last n, b)] :=
  toWord_mk_of_isReduced (isReduced_single _)

lemma toWord_inlFG {n : ℕ} (g : FG n) :
    (inlFG g).toWord = g.toWord.map (fun p => (p.1.castSucc, p.2)) := by
  have hred : FreeGroup.IsReduced (g.toWord.map (fun p => (p.1.castSucc, p.2))) := by
    have hg := (isReduced_iff_adj g.toWord).mp g.isReduced_toWord
    rw [isReduced_iff_adj, List.isChain_map]
    exact hg.imp fun p q hpq ⟨h1, h2⟩ => hpq ⟨Fin.castSucc_injective n h1, h2⟩
  have hmk : inlFG g = FreeGroup.mk (g.toWord.map (fun p => (p.1.castSucc, p.2))) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := g)]
    generalize g.toWord = w
    induction w with
    | nil => rfl
    | cons p ws ih =>
      rcases p with ⟨i, b⟩
      rw [mk_single_mul (i, b) ws, map_mul, ih, List.map_cons,
        mk_single_mul (i.castSucc, b), inlFG_mk_single]
  rw [hmk, toWord_mk_of_isReduced hred]

lemma inlFG_injective (n : ℕ) : Function.Injective (inlFG (n := n)) := by
  intro g₁ g₂ h
  apply FreeGroup.toWord_injective
  have hw := congrArg FreeGroup.toWord h
  rw [toWord_inlFG, toWord_inlFG] at hw
  have hfn : Function.Injective (fun p : Fin n × Bool => (p.1.castSucc, p.2)) := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (Fin.castSucc_injective n hpq.1) hpq.2
  exact List.map_injective_iff.mpr hfn hw

lemma toWord_inlFG_ne_last {n : ℕ} (g : FG n) {p : Fin (n + 1) × Bool}
    (hp : p ∈ (inlFG g).toWord) : p.1 ≠ Fin.last n := by
  rw [toWord_inlFG, List.mem_map] at hp
  rcases hp with ⟨q, _, rfl⟩
  exact Fin.castSucc_ne_last q.1

lemma mem_range_inlFG_iff {n : ℕ} (u : FG (n + 1)) :
    u ∈ Set.range (inlFG (n := n)) ↔ ∀ p ∈ u.toWord, p.1 ≠ Fin.last n := by
  constructor
  · rintro ⟨g, rfl⟩ p hp; exact toWord_inlFG_ne_last g hp
  · intro hall
    have liftList : ∀ w : List (Fin (n + 1) × Bool), (∀ p ∈ w, p.1 ≠ Fin.last n) →
        ∃ g : FG n, inlFG g = FreeGroup.mk w := by
      intro w
      induction w with
      | nil => intro _; exact ⟨1, rfl⟩
      | cons p ws ih =>
        intro hw
        obtain ⟨i, hi⟩ := Fin.eq_castSucc_of_ne_last (hw p List.mem_cons_self)
        obtain ⟨g', hg'⟩ := ih (fun q hq => hw q (List.mem_cons_of_mem p hq))
        refine ⟨FreeGroup.mk [(i, p.2)] * g', ?_⟩
        rw [map_mul, hg', mk_single_mul p ws, inlFG_mk_single, hi]
    obtain ⟨g, hg⟩ := liftList u.toWord hall
    exact ⟨g, by rwa [FreeGroup.mk_toWord] at hg⟩

/-! ### Cyclically reduced words, torsion-freeness, and invariant `lastCount` -/

def isCycRed {α : Type*} [DecidableEq α] (w : List (α × Bool)) : Prop :=
  FreeGroup.IsReduced w ∧ ∀ p ∈ w.head?, ∀ q ∈ w.getLast?, ¬ isCancelPair p q

def lastCount {n : ℕ} (w : List (Fin (n + 1) × Bool)) : ℕ :=
  w.countP (fun p => p.1 == Fin.last n)

lemma exists_conj_cycRed {α : Type*} [DecidableEq α] (u : FreeGroup α) (hu : u ≠ 1) :
    ∃ v s : FreeGroup α, s * u * s⁻¹ = v ∧ v.toWord ≠ [] ∧ isCycRed v.toWord := by
  suffices H : ∀ k (u : FreeGroup α), u.toWord.length ≤ k → u ≠ 1 →
      ∃ v s : FreeGroup α, s * u * s⁻¹ = v ∧ v.toWord ≠ [] ∧ isCycRed v.toWord from
    H u.toWord.length u le_rfl hu
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u hlen hu
    have hne : u.toWord ≠ [] := fun h => hu (FreeGroup.toWord_eq_nil_iff.mp h)
    by_cases hcyc : ∀ p ∈ u.toWord.head?, ∀ q ∈ u.toWord.getLast?, ¬ isCancelPair p q
    · exact ⟨u, 1, by simp, hne, ⟨u.isReduced_toWord, hcyc⟩⟩
    · have hex : ∃ p, p ∈ u.toWord.head? ∧ ∃ q, q ∈ u.toWord.getLast? ∧ isCancelPair p q := by
        by_contra hno
        exact hcyc fun p hp q hq hc => hno ⟨p, hp, q, hq, hc⟩
      rcases hex with ⟨p, hp, q, hq, hcancel⟩
      have hge2 : 2 ≤ u.toWord.length := by
        rcases hw : u.toWord with _ | ⟨a, _ | ⟨b, rest⟩⟩
        · exact absurd hw hne
        · rw [hw] at hp hq
          simp only [List.head?_cons, List.getLast?_singleton, Option.mem_def,
            Option.some.injEq] at hp hq
          subst hp; subst hq
          exact absurd hcancel.2 (Bool.self_ne_not a.2)
        · simp
      obtain ⟨a, rest, hw1⟩ := List.exists_cons_of_ne_nil hne
      have hrest_ne : rest ≠ [] := fun hr => by simp [hw1, hr] at hge2
      let mid := rest.dropLast
      let b := rest.getLast hrest_ne
      have hw : u.toWord = [a] ++ mid ++ [b] := by
        simp [hw1, mid, b, List.dropLast_append_getLast hrest_ne]
      have ha : a = p := by
        rw [hw1, List.head?_cons, Option.mem_def, Option.some.injEq] at hp; exact hp
      have hb : b = q := by
        rw [hw, List.getLast?_concat, Option.mem_def, Option.some.injEq] at hq
        exact hq
      rw [← ha, ← hb] at hcancel
      have hb_eq : b = (a.1, !a.2) := Prod.ext hcancel.1.symm (by rw [hcancel.2, Bool.not_not])
      let t : FreeGroup α := FreeGroup.mk [(a.1, !a.2)]
      have hconj : t * u * t⁻¹ = FreeGroup.mk mid := by
        have hu_eq : u = FreeGroup.mk [a] * FreeGroup.mk mid * t := by
          conv_lhs => rw [← FreeGroup.mk_toWord (x := u), hw, hb_eq]
          simp [t, FreeGroup.mul_mk]
        rw [hu_eq, ← mul_assoc, ← mul_assoc, mk_inv_mul_single a, one_mul, mul_inv_cancel_right]
      have hmid_ne : FreeGroup.mk mid ≠ 1 := fun h1 => hu (by
        have : t⁻¹ * (t * u * t⁻¹) * t = t⁻¹ * 1 * t := by rw [hconj, h1]
        simpa [mul_assoc] using this)
      have hmid_len : (FreeGroup.mk mid).toWord.length < k := by
        have hsub : FreeGroup.IsReduced mid := by
          have hr := (isReduced_iff_adj u.toWord).mp u.isReduced_toWord
          rw [hw, List.append_assoc] at hr
          exact (isReduced_iff_adj mid).mpr hr.right_of_append.left_of_append
        rw [toWord_mk_of_isReduced hsub]
        have : u.toWord.length = mid.length + 2 := by simp [hw]
        omega
      obtain ⟨v, s, hs, hvne, hvcyc⟩ := ih _ hmid_len (FreeGroup.mk mid) le_rfl hmid_ne
      exact ⟨v, s * t, by rw [← hs, ← hconj]; group, hvne, hvcyc⟩

lemma toWord_pow_of_cycRed {α : Type*} [DecidableEq α] {v : FreeGroup α}
    (hcyc : isCycRed v.toWord) {r : ℕ} (hr : 0 < r) :
    (v ^ r).toWord = (List.replicate r v.toWord).flatten := by
  by_cases hnil : v.toWord = []
  · have hv1 : v = 1 := FreeGroup.toWord_eq_nil_iff.mp hnil
    subst hv1; simp [hnil]
  · induction r with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp
      · have hk : 0 < k + 1 := Nat.succ_pos k
        have hlast : (v ^ (k + 1)).toWord.getLast? = v.toWord.getLast? := by
          rw [ih hk, List.replicate_succ', List.flatten_concat,
            List.getLast?_append_of_ne_nil _ hnil]
        rw [pow_succ, toWord_mul_of_boundary fun p hp q hq hc =>
          hcyc.2 q hq p (by rwa [← hlast]) (isCancelPair_symm hc)]
        rw [ih hk]
        conv_rhs => rw [List.replicate_succ', List.flatten_concat]

lemma freeGroup_pow_ne_one {α : Type*} [DecidableEq α] {u : FreeGroup α} (hu : u ≠ 1)
    {r : ℕ} (hr : 0 < r) : u ^ r ≠ 1 := by
  obtain ⟨v, s, hs, hvne, hvcyc⟩ := exists_conj_cycRed u hu
  intro h1
  have hconj_pow : ∀ m : ℕ, (s * u * s⁻¹) ^ m = s * u ^ m * s⁻¹ := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, pow_succ]; group
  have hvr : v ^ r = 1 := by rw [← hs, hconj_pow, h1, mul_one, mul_inv_cancel]
  have hw := (toWord_pow_of_cycRed hvcyc hr).symm
  rw [hvr, FreeGroup.toWord_one] at hw
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [List.replicate_succ, List.flatten_cons, List.append_eq_nil_iff] at hw
  exact hvne hw.1

lemma conj_single_cycRed {n : ℕ} (a : Fin (n + 1) × Bool) (w : List (Fin (n + 1) × Bool))
    (hne : w ≠ []) (hcyc : isCycRed w) :
    (∃ w', (FreeGroup.mk [a] * FreeGroup.mk w * (FreeGroup.mk [a])⁻¹).toWord = w' ∧
      w' ≠ [] ∧ isCycRed w' ∧ lastCount w' = lastCount w) ∨
    (FreeGroup.mk [a] * FreeGroup.mk w * (FreeGroup.mk [a])⁻¹).toWord =
      [a] ++ w ++ [(a.1, !a.2)] := by
  obtain ⟨p, rest, hw1⟩ := List.exists_cons_of_ne_nil hne
  by_cases hleft : isCancelPair a p
  · left
    have hp_eq : p = (a.1, !a.2) := Prod.ext hleft.1.symm (by rw [hleft.2, Bool.not_not])
    let w' : List (Fin (n + 1) × Bool) := rest ++ [(a.1, !a.2)]
    have hprod : FreeGroup.mk [a] * FreeGroup.mk w * (FreeGroup.mk [a])⁻¹ = FreeGroup.mk w' := by
      have h1 : FreeGroup.mk [a] * FreeGroup.mk w = FreeGroup.mk rest := by
        rw [hw1, hp_eq, mk_single_mul _ rest, ← mul_assoc, mk_single_mul_inv a, one_mul]
      rw [h1, mk_single_inv a, FreeGroup.mul_mk]
    have hw'_red : FreeGroup.IsReduced w' := by
      have hr := (isReduced_iff_adj w).mp hcyc.1
      rw [hw1] at hr
      refine isReduced_append_of_boundary ((isReduced_iff_adj rest).mpr hr.tail)
        (isReduced_single _) fun q hq r hr' => ?_
      simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hr'
      subst hr'
      have hqlast : q ∈ w.getLast? := by
        rw [hw1, List.getLast?_cons_of_ne_nil (ne_nil_of_getLast?_mem hq)]; exact hq
      rw [← hp_eq]
      exact fun hc => hcyc.2 p (by simp [hw1]) q hqlast (isCancelPair_symm hc)
    have hw'_cyc : isCycRed w' := ⟨hw'_red, fun q hq r hr' => by
      have hr_eq : r = p := by
        rw [hp_eq]
        change r ∈ (rest ++ [(a.1, !a.2)]).getLast? at hr'
        rw [List.getLast?_concat] at hr'
        exact Option.some.inj hr'.symm
      rw [hr_eq]
      rcases rest with _ | ⟨q₀, rs⟩
      · simp only [w', List.nil_append, List.head?_singleton, Option.mem_def,
          Option.some.injEq] at hq
        rw [← hq, hp_eq]; exact fun hc => Bool.self_ne_not (!a.2) hc.2
      · simp only [w', List.cons_append, List.head?_cons, Option.mem_def,
          Option.some.injEq] at hq
        subst hq
        have hch := (isReduced_iff_adj w).mp hcyc.1
        rw [hw1] at hch
        exact fun hc => (List.isChain_cons_cons.mp hch).1 (isCancelPair_symm hc)⟩
    have hw'_cnt : lastCount w' = lastCount w := by
      simp only [w', hw1, hp_eq, lastCount, List.countP_append, List.countP_cons, List.countP_nil]
      omega
    exact ⟨w', by rw [hprod, toWord_mk_of_isReduced hw'_red], by simp [w'], hw'_cyc, hw'_cnt⟩
  · by_cases hright : ∀ q ∈ w.getLast?, ¬ isCancelPair q (a.1, !a.2)
    · right
      have hred1 : FreeGroup.IsReduced ([a] ++ w) :=
        isReduced_append_of_boundary (isReduced_single a) hcyc.1 fun x hx y hy => by
          simp at hx; rw [hw1] at hy; simp at hy; subst hx; subst hy; exact hleft
      have hred2 : FreeGroup.IsReduced ([a] ++ w ++ [(a.1, !a.2)]) :=
        isReduced_append_of_boundary hred1 (isReduced_single _) fun x hx y hy => by
          rw [List.getLast?_append_of_ne_nil _ hne] at hx
          simp at hy; subst hy; exact hright x hx
      rw [mk_single_inv a, FreeGroup.mul_mk, FreeGroup.mul_mk, toWord_mk_of_isReduced hred2]
    · left
      have hlast_eq : w.getLast hne = a := by
        have hmem : w.getLast hne ∈ w.getLast? := List.getLast?_eq_some_getLast hne
        have hc : isCancelPair (w.getLast hne) (a.1, !a.2) := by
          by_contra hn; exact hright fun q hq => by
            have : q = w.getLast hne :=
              Option.some.inj (hq.symm.trans (List.getLast?_eq_some_getLast hne))
            rwa [this]
        exact Prod.ext hc.1 (by rw [hc.2, Bool.not_not])
      let pre := w.dropLast
      have hw_split : w = pre ++ [a] := by
        conv_lhs => rw [← List.dropLast_append_getLast hne, hlast_eq]
      let w' := [a] ++ pre
      have hprod : FreeGroup.mk [a] * FreeGroup.mk w * (FreeGroup.mk [a])⁻¹ = FreeGroup.mk w' := by
        have : FreeGroup.mk w = FreeGroup.mk pre * FreeGroup.mk [a] := by
          rw [hw_split, ← FreeGroup.mul_mk]
        rw [this, ← mul_assoc, mul_inv_cancel_right, FreeGroup.mul_mk]
      have hpre_red : FreeGroup.IsReduced pre := by
        have hr := (isReduced_iff_adj w).mp hcyc.1
        rw [hw_split] at hr
        exact (isReduced_iff_adj pre).mpr hr.left_of_append
      have hw'_red : FreeGroup.IsReduced w' :=
        isReduced_append_of_boundary (isReduced_single a) hpre_red fun x hx y hy => by
          simp at hx; subst hx
          have hyh : y ∈ w.head? := by
            rw [hw_split, List.head?_append_of_ne_nil _ (ne_nil_of_head?_mem hy)]; exact hy
          have hal : a ∈ w.getLast? := by rw [hw_split, List.getLast?_concat]; simp
          exact fun hc => hcyc.2 y hyh a hal (isCancelPair_symm hc)
      have hw'_cyc : isCycRed w' := ⟨hw'_red, fun x hx y hy => by
        have hxa : x = a := by simp [w'] at hx; exact hx.symm
        rw [hxa]
        rcases hpre : pre.getLast? with _ | q
        · have hpnil : pre = [] := List.getLast?_eq_none_iff.mp hpre
          have hya : y = a := by simp [w', hpnil] at hy; exact hy.symm
          rw [hya]; exact fun hc => Bool.self_ne_not a.2 hc.2
        · have hpnil : pre ≠ [] := fun h => by simp [h] at hpre
          have hyq : y = q := by
            change y ∈ ([a] ++ pre).getLast? at hy
            rw [List.getLast?_append_of_ne_nil _ hpnil, hpre] at hy
            exact Option.some.inj hy.symm
          rw [hyq]
          have hr := (isReduced_iff_adj w).mp hcyc.1
          rw [hw_split, ← List.dropLast_append_getLast hpnil, List.append_assoc] at hr
          have h2 := hr.right_of_append
          have hq : pre.getLast hpnil = q :=
            Option.some.inj ((List.getLast?_eq_some_getLast hpnil).symm.trans hpre)
          rw [hq] at h2
          exact fun hc => (List.isChain_cons_cons.mp h2).1 (isCancelPair_symm hc)⟩
      have hw'_cnt : lastCount w' = lastCount w := by
        simp only [w', hw_split, lastCount, List.countP_append, List.countP_cons, List.countP_nil]
        omega
      exact ⟨w', by rw [hprod, toWord_mk_of_isReduced hw'_red], by simp [w'], hw'_cyc, hw'_cnt⟩

lemma lastCount_conj_ge {n : ℕ} (s v : FG (n + 1)) (hne : v.toWord ≠ [])
    (hcyc : isCycRed v.toWord) :
    lastCount v.toWord ≤ lastCount (s * v * s⁻¹).toWord := by
  let invList (l : List (Fin (n + 1) × Bool)) : List (Fin (n + 1) × Bool) :=
    l.reverse.map (fun p => (p.1, !p.2))
  suffices H : ∀ (u : List (Fin (n + 1) × Bool)), FreeGroup.IsReduced u →
      ∃ (p w' : List (Fin (n + 1) × Bool)),
        (FreeGroup.mk u * v * (FreeGroup.mk u)⁻¹).toWord = p ++ w' ++ invList p ∧
        w' ≠ [] ∧ isCycRed w' ∧ lastCount w' = lastCount v.toWord ∧
        FreeGroup.IsReduced (p ++ w' ++ invList p) by
    obtain ⟨p, w', hw, _, _, hcnt, _⟩ := H s.toWord s.isReduced_toWord
    rw [FreeGroup.mk_toWord] at hw
    rw [hw, ← hcnt]
    simp only [lastCount, List.countP_append]; omega
  intro u
  induction u with
  | nil =>
    intro _
    refine ⟨[], v.toWord, ?_, hne, hcyc, rfl, by simpa [invList] using hcyc.1⟩
    have h1 : (FreeGroup.mk ([] : List (Fin (n + 1) × Bool))) = 1 := rfl
    simp [h1, invList]
  | cons a us ih =>
    intro hred
    have hus_red : FreeGroup.IsReduced us :=
      (isReduced_iff_adj us).mpr ((isReduced_iff_adj _).mp hred).tail
    obtain ⟨p, w', hw, hw'ne, hw'cyc, hcnt, hpred⟩ := ih hus_red
    have hstep : FreeGroup.mk (a :: us) * v * (FreeGroup.mk (a :: us))⁻¹ =
        FreeGroup.mk [a] * (FreeGroup.mk us * v * (FreeGroup.mk us)⁻¹) * (FreeGroup.mk [a])⁻¹ := by
      rw [mk_single_mul a us]; group
    have hmid :
        FreeGroup.mk us * v * (FreeGroup.mk us)⁻¹ = FreeGroup.mk (p ++ w' ++ invList p) := by
      rw [← hw, FreeGroup.mk_toWord]
    rcases p with _ | ⟨b, ps⟩
    · simp only [List.nil_append, List.append_nil, invList, List.reverse_nil, List.map_nil]
        at hmid hpred
      rw [hstep, hmid]
      rcases conj_single_cycRed a w' hw'ne hw'cyc with ⟨w'', hw'', hne'', hcyc'', hcnt''⟩ | hexp
      · refine ⟨[], w'', by simpa [invList] using hw'', hne'', hcyc'', hcnt''.trans hcnt, ?_⟩
        simpa [invList] using hw'' ▸ (FreeGroup.mk [a] * FreeGroup.mk w' *
          (FreeGroup.mk [a])⁻¹).isReduced_toWord
      · refine ⟨[a], w', by simpa [invList] using hexp, hw'ne, hw'cyc, hcnt, ?_⟩
        have hred' := (FreeGroup.mk [a] * FreeGroup.mk w' * (FreeGroup.mk [a])⁻¹).isReduced_toWord
        rw [hexp] at hred'
        simpa [invList] using hred'
    · have hinv_cons : invList (b :: ps) = invList ps ++ [(b.1, !b.2)] := by simp [invList]
      by_cases hab : isCancelPair a b
      · have hb_eq : b = (a.1, !a.2) := Prod.ext hab.1.symm (by rw [hab.2, Bool.not_not])
        have hbinv : (b.1, !b.2) = a := by simp [hb_eq]
        have hsub_red : FreeGroup.IsReduced (ps ++ w' ++ invList ps) := by
          have hr := (isReduced_iff_adj _).mp hpred
          rw [hinv_cons, List.cons_append, List.cons_append, ← List.append_assoc] at hr
          exact (isReduced_iff_adj _).mpr hr.tail.left_of_append
        have hval : FreeGroup.mk [a] * FreeGroup.mk ((b :: ps) ++ w' ++ invList (b :: ps)) *
            (FreeGroup.mk [a])⁻¹ = FreeGroup.mk (ps ++ w' ++ invList ps) := by
          have hsplit : (b :: ps) ++ w' ++ invList (b :: ps) =
              [b] ++ (ps ++ w' ++ invList ps) ++ [a] := by
            simp [hinv_cons, hbinv, List.append_assoc]
          rw [hsplit, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← mul_assoc, ← mul_assoc,
            hb_eq, mk_single_mul_inv a, one_mul, mul_inv_cancel_right]
        exact ⟨ps, w', by rw [hstep, hmid, hval, toWord_mk_of_isReduced hsub_red],
          hw'ne, hw'cyc, hcnt, hsub_red⟩
      · have hbig_red : FreeGroup.IsReduced ((a :: b :: ps) ++ w' ++ invList (a :: b :: ps)) := by
          have hinv_a : invList (a :: b :: ps) = invList (b :: ps) ++ [(a.1, !a.2)] := by
            simp [invList]
          rw [hinv_a]
          have h1 : FreeGroup.IsReduced ([a] ++ ((b :: ps) ++ w' ++ invList (b :: ps))) :=
            isReduced_append_of_boundary (isReduced_single a) hpred fun x hx y hy => by
              simp at hx hy; subst hx; subst hy; exact hab
          have h2 : FreeGroup.IsReduced
              ([a] ++ ((b :: ps) ++ w' ++ invList (b :: ps)) ++ [(a.1, !a.2)]) :=
            isReduced_append_of_boundary h1 (isReduced_single _) fun x hx y hy => by
              simp at hy; subst hy
              have hne_m : (b :: ps) ++ w' ++ invList (b :: ps) ≠ [] := by simp
              rw [List.getLast?_append_of_ne_nil _ hne_m, hinv_cons,
                show (b :: ps) ++ w' ++ (invList ps ++ [(b.1, !b.2)]) =
                  ((b :: ps) ++ w' ++ invList ps) ++ [(b.1, !b.2)] by simp [List.append_assoc],
                List.getLast?_concat] at hx
              simp at hx; subst hx
              exact fun hc => hab ⟨hc.1.symm, by
                have hc2 : (!b.2) = !(!a.2) := hc.2
                cases ha2 : a.2 <;> cases hb2 : b.2 <;> simp_all⟩
          simpa [List.append_assoc] using h2
        have hval : FreeGroup.mk [a] * FreeGroup.mk ((b :: ps) ++ w' ++ invList (b :: ps)) *
            (FreeGroup.mk [a])⁻¹ =
            FreeGroup.mk ((a :: b :: ps) ++ w' ++ invList (a :: b :: ps)) := by
          rw [mk_single_inv a]; simp [invList, FreeGroup.mul_mk, List.append_assoc]
        exact ⟨a :: b :: ps, w', by rw [hstep, hmid, hval, toWord_mk_of_isReduced hbig_red],
          hw'ne, hw'cyc, hcnt, hbig_red⟩

lemma conj_pow_not_mem_inlFG {n : ℕ} {v : FG (n + 1)} (hcyc : isCycRed v.toWord)
    (hcnt : 0 < lastCount v.toWord) {r : ℕ} (hr : 0 < r) (s : FG (n + 1)) :
    s * v ^ r * s⁻¹ ∉ Set.range (inlFG (n := n)) := by
  have hvr_word := toWord_pow_of_cycRed hcyc hr
  have hvr_cnt : 0 < lastCount (v ^ r).toWord := by
    rw [hvr_word]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    simp only [List.replicate_succ, List.flatten_cons, lastCount, List.countP_append]
    exact Nat.add_pos_left hcnt _
  have hvr_ne : (v ^ r).toWord ≠ [] := fun h => by simp [h, lastCount] at hvr_cnt
  have hvr_cyc : isCycRed (v ^ r).toWord := ⟨(v ^ r).isReduced_toWord, fun p hp q hq => by
    have hvne : v.toWord ≠ [] := fun h => by simp [h, lastCount] at hcnt
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have hp' : p ∈ v.toWord.head? := by
      rwa [hvr_word, List.replicate_succ, List.flatten_cons,
        List.head?_append_of_ne_nil _ hvne] at hp
    have hq' : q ∈ v.toWord.getLast? := by
      rwa [hvr_word, List.replicate_succ', List.flatten_concat,
        List.getLast?_append_of_ne_nil _ hvne] at hq
    exact hcyc.2 p hp' q hq'⟩
  have hge := lt_of_lt_of_le hvr_cnt (lastCount_conj_ge s (v ^ r) hvr_ne hvr_cyc)
  intro hmem
  have hall := (mem_range_inlFG_iff _).mp hmem
  have hzero : lastCount (s * v ^ r * s⁻¹).toWord = 0 :=
    List.countP_eq_zero.mpr fun p hp => by simp [hall p hp]
  omega

lemma conj_inlFG_not_mem_inlFG {n : ℕ} {g : FG n} (hg : g ≠ 1) {r : ℕ} (hr : 0 < r)
    {s : FG (n + 1)} (hs : s ∉ Set.range (inlFG (n := n))) :
    s⁻¹ * inlFG (g ^ r) * s ∉ Set.range (inlFG (n := n)) := by
  have hgr : g ^ r ≠ 1 := freeGroup_pow_ne_one hg hr
  let isOld : Fin (n + 1) × Bool → Bool := fun p => p.1 != Fin.last n
  have hex : ∃ (g₀ : FG n) (t : FG (n + 1)),
      s = inlFG g₀ * t ∧ ∃ b, t.toWord.head? = some (Fin.last n, b) := by
    have hhas : ∃ p ∈ s.toWord, p.1 = Fin.last n := by
      by_contra hno
      exact hs ((mem_range_inlFG_iff s).mpr fun p hp h => hno ⟨p, hp, h⟩)
    let pre := s.toWord.takeWhile isOld
    let suf := s.toWord.dropWhile isOld
    have hsplit : s.toWord = pre ++ suf := List.takeWhile_append_dropWhile.symm
    have hpre_all : ∀ p ∈ pre, p.1 ≠ Fin.last n := fun p hp => by
      have := List.mem_takeWhile_imp hp; simpa [isOld] using this
    have hsch := (isReduced_iff_adj _).mp s.isReduced_toWord
    rw [hsplit] at hsch
    have hpre_red : FreeGroup.IsReduced pre := (isReduced_iff_adj pre).mpr hsch.left_of_append
    obtain ⟨g₀, hg₀⟩ : FreeGroup.mk pre ∈ Set.range (inlFG (n := n)) := by
      rw [mem_range_inlFG_iff, toWord_mk_of_isReduced hpre_red]; exact hpre_all
    have hsuf_ne : suf ≠ [] := fun hnil => by
      rcases hhas with ⟨p, hp, hpl⟩
      rw [hsplit, hnil, List.append_nil] at hp
      exact hpre_all p hp hpl
    have hsuf_red : FreeGroup.IsReduced suf := (isReduced_iff_adj suf).mpr hsch.right_of_append
    have hnot : isOld (suf.head hsuf_ne) = false := List.head_dropWhile_not isOld hsuf_ne
    have hql : (suf.head hsuf_ne).1 = Fin.last n := by simpa [isOld] using hnot
    refine ⟨g₀, FreeGroup.mk suf, ?_, (suf.head hsuf_ne).2, ?_⟩
    · rw [hg₀, FreeGroup.mul_mk, ← hsplit, FreeGroup.mk_toWord]
    · rw [toWord_mk_of_isReduced hsuf_red, List.head?_eq_some_head hsuf_ne]
      exact congrArg some (Prod.ext hql rfl)
  rcases hex with ⟨g₀, t, rfl, b, hthead⟩
  set g' := g₀⁻¹ * g ^ r * g₀
  have hmid : (inlFG g₀ * t)⁻¹ * inlFG (g ^ r) * (inlFG g₀ * t) = t⁻¹ * inlFG g' * t := by
    simp only [g', mul_inv_rev, map_mul, map_inv, mul_assoc]
  rw [hmid]
  have hg' : g' ≠ 1 := fun h1 => hgr (by
    have : g₀ * g' * g₀⁻¹ = g₀ * 1 * g₀⁻¹ := by rw [h1]
    simpa [g', mul_assoc] using this)
  have htne : t.toWord ≠ [] := ne_nil_of_head?_mem hthead
  obtain ⟨q, qs, hqs⟩ := List.exists_cons_of_ne_nil htne
  have hq : q = (Fin.last n, b) := by
    rw [hqs, List.head?_cons] at hthead; exact Option.some.inj hthead
  have htinv_last : t⁻¹.toWord.getLast? = some (Fin.last n, !b) := by
    rw [FreeGroup.toWord_inv, FreeGroup.invRev, hqs, hq]; simp
  have hw1 : (t⁻¹ * inlFG g').toWord = t⁻¹.toWord ++ (inlFG g').toWord :=
    toWord_mul_of_boundary fun p hp q' hq' hc => by
      have hp1 : p.1 = Fin.last n := by
        rw [htinv_last] at hp; exact congrArg Prod.fst (Option.some.inj hp.symm)
      exact toWord_inlFG_ne_last g' (List.mem_of_head? hq') (hc.1.symm.trans hp1)
  have hg'_ne : (inlFG g').toWord ≠ [] := fun h =>
    hg' (inlFG_injective n (FreeGroup.toWord_eq_nil_iff.mp h))
  have hw2 : (t⁻¹ * inlFG g' * t).toWord = t⁻¹.toWord ++ (inlFG g').toWord ++ t.toWord := by
    rw [toWord_mul_of_boundary, hw1]
    intro p hp q' hq' hc
    rw [hw1, List.getLast?_append_of_ne_nil _ hg'_ne] at hp
    have hq1 : q'.1 = Fin.last n := by
      rw [hthead] at hq'; exact congrArg Prod.fst (Option.some.inj hq'.symm)
    exact toWord_inlFG_ne_last g' (List.mem_of_getLast? hp) (hc.1.trans hq1)
  intro hmem
  have hall := (mem_range_inlFG_iff _).mp hmem
  have hmem_t : (Fin.last n, b) ∈ t.toWord := List.mem_of_head? hthead
  exact hall (Fin.last n, b) (by rw [hw2]; simp [hmem_t]) rfl

/-! ### Left cosets `FG (n + 1) / FG n`, Bass-Serre blocks,
  and hyperbolic syllable decomposition -/

abbrev CosetFG (n : ℕ) : Type :=
  FG (n + 1) ⧸ (inlFG (n := n)).range

def baseCoset (n : ℕ) : CosetFG n :=
  QuotientGroup.mk 1

lemma coset_eq_iff {n : ℕ} {u₁ u₂ : FG (n + 1)} :
    (QuotientGroup.mk u₁ : CosetFG n) = QuotientGroup.mk u₂ ↔
      u₁⁻¹ * u₂ ∈ Set.range (inlFG (n := n)) :=
  QuotientGroup.eq

lemma smul_baseCoset_eq_baseCoset_iff {n : ℕ} {u : FG (n + 1)} :
    u • baseCoset n = baseCoset n ↔ u ∈ Set.range (inlFG (n := n)) := by
  change (QuotientGroup.mk (u * 1) : CosetFG n) = QuotientGroup.mk 1 ↔ _
  rw [mul_one, coset_eq_iff, mul_one]
  exact ⟨fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [map_inv, hg, inv_inv]⟩,
    fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [map_inv, hg]⟩⟩

noncomputable def cosetRep {n : ℕ} (c : CosetFG n) : FG (n + 1) := by
  classical
  exact if c = baseCoset n then 1 else Quotient.out c

lemma mk_cosetRep {n : ℕ} (c : CosetFG n) :
    (QuotientGroup.mk (cosetRep c) : CosetFG n) = c := by
  classical
  unfold cosetRep
  split_ifs with h
  · exact h.symm
  · exact Quotient.out_eq c

lemma cosetRep_base (n : ℕ) : cosetRep (baseCoset n) = 1 := by
  classical simp [cosetRep]

noncomputable def cosetCocycle {n : ℕ} (u : FG (n + 1)) (c : CosetFG n) : FG n :=
  have hmem : (cosetRep (u • c))⁻¹ * (u * cosetRep c) ∈ Set.range (inlFG (n := n)) := by
    rw [← coset_eq_iff, mk_cosetRep]
    change u • c = u • (QuotientGroup.mk (cosetRep c) : CosetFG n)
    rw [mk_cosetRep]
  hmem.choose

lemma inlFG_cosetCocycle {n : ℕ} (u : FG (n + 1)) (c : CosetFG n) :
    inlFG (cosetCocycle u c) = (cosetRep (u • c))⁻¹ * u * cosetRep c := by
  have hmem : (cosetRep (u • c))⁻¹ * (u * cosetRep c) ∈ Set.range (inlFG (n := n)) := by
    rw [← coset_eq_iff, mk_cosetRep]
    change u • c = u • (QuotientGroup.mk (cosetRep c) : CosetFG n)
    rw [mk_cosetRep]
  exact hmem.choose_spec.trans (mul_assoc _ _ _).symm

lemma cosetCocycle_one {n : ℕ} (c : CosetFG n) : cosetCocycle 1 c = 1 :=
  inlFG_injective n (by rw [inlFG_cosetCocycle, one_smul, mul_one, inv_mul_cancel, map_one])

lemma cosetCocycle_mul {n : ℕ} (u₁ u₂ : FG (n + 1)) (c : CosetFG n) :
    cosetCocycle (u₁ * u₂) c = cosetCocycle u₁ (u₂ • c) * cosetCocycle u₂ c :=
  inlFG_injective n (by
    rw [map_mul, inlFG_cosetCocycle, inlFG_cosetCocycle, inlFG_cosetCocycle, mul_smul]
    group)

lemma cosetCocycle_inlFG_base {n : ℕ} (g : FG n) :
    cosetCocycle (inlFG g) (baseCoset n) = g :=
  inlFG_injective n (by
    have hfix : inlFG g • baseCoset n = baseCoset n :=
      smul_baseCoset_eq_baseCoset_iff.mpr ⟨g, rfl⟩
    rw [inlFG_cosetCocycle, hfix, cosetRep_base, inv_one, one_mul, mul_one])

/-- Blocks of the Bass-Serre tree: vertices `CosetFG n` and edges `FG (n + 1)`. -/
def Block (n : ℕ) : Type := CosetFG n ⊕ FG (n + 1)

instance instDecidableEqBlock (n : ℕ) [DecidableEq (CosetFG n)] : DecidableEq (Block n) :=
  inferInstanceAs (DecidableEq (CosetFG n ⊕ FG (n + 1)))

def blockSmul {n : ℕ} (u : FG (n + 1)) : Block n → Block n
  | Sum.inl c => Sum.inl (u • c)
  | Sum.inr w => Sum.inr (u * w)

instance instMulActionBlock (n : ℕ) : MulAction (FG (n + 1)) (Block n) where
  smul := blockSmul
  one_smul b := by
    cases b with
    | inl c => exact congrArg Sum.inl (one_smul _ c)
    | inr w => exact congrArg Sum.inr (one_mul w)
  mul_smul u₁ u₂ b := by
    cases b with
    | inl c => exact congrArg Sum.inl (mul_smul u₁ u₂ c)
    | inr w => exact congrArg Sum.inr (mul_assoc u₁ u₂ w)

/-! ### Syllable decomposition of hyperbolic elements and Bass-Serre support lemma -/

structure HypData (n : ℕ) where
  len : ℕ
  len_pos : 0 < len
  g : ℕ → FG n
  eps : ℕ → Bool
  g_per : ∀ k, g (k + len) = g k
  eps_per : ∀ k, eps (k + len) = eps k
  no_cancel : ∀ k, eps k = !(eps (k + 1)) → g (k + 1) ≠ 1

def HypData.idx {n : ℕ} (D : HypData n) (k : ℤ) : ℕ :=
  (k % (D.len : ℤ)).toNat

lemma HypData.g_idx_add_one {n : ℕ} (D : HypData n) (k : ℤ) :
    D.g (D.idx (k + 1)) = D.g (D.idx k + 1) := by
  have hL : (0 : ℤ) < D.len := Int.natCast_pos.mpr D.len_pos
  have hnn : 0 ≤ k % D.len := Int.emod_nonneg k hL.ne'
  have hlt : k % D.len < D.len := Int.emod_lt_of_pos k hL
  have hidx : (D.idx k : ℤ) = k % D.len := Int.toNat_of_nonneg hnn
  by_cases hlast : D.idx k + 1 = D.len
  · have hmod : (k + 1) % D.len = 0 := by
      rw [← Int.emod_add_emod, ← hidx]
      have : ((D.idx k : ℤ) + 1) = D.len := by exact_mod_cast hlast
      rw [this, Int.emod_self]
    have h0 : D.idx (k + 1) = 0 := by simp [HypData.idx, hmod]
    rw [h0, hlast, ← zero_add D.len, D.g_per]
  · have hlt' : D.idx k + 1 < D.len := by omega
    have hmod : (k + 1) % D.len = ((D.idx k + 1 : ℕ) : ℤ) := by
      have h1lt : (1 : ℤ) < D.len := by omega
      have h1mod : (1 : ℤ) % D.len = 1 := Int.emod_eq_of_lt (by omega) h1lt
      rw [Int.add_emod, ← hidx, h1mod,
        show (D.idx k : ℤ) + 1 = ((D.idx k + 1 : ℕ) : ℤ) by push_cast; ring]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt')
    have heq : D.idx (k + 1) = D.idx k + 1 := by
      rw [HypData.idx, hmod, Int.toNat_natCast]
    rw [heq]

lemma HypData.eps_idx_add_one {n : ℕ} (D : HypData n) (k : ℤ) :
    D.eps (D.idx (k + 1)) = D.eps (D.idx k + 1) := by
  have hL : (0 : ℤ) < D.len := Int.natCast_pos.mpr D.len_pos
  have hidx : (D.idx k : ℤ) = k % D.len := Int.toNat_of_nonneg (Int.emod_nonneg k hL.ne')
  have hlt : k % D.len < D.len := Int.emod_lt_of_pos k hL
  by_cases hlast : D.idx k + 1 = D.len
  · have hmod : (k + 1) % D.len = 0 := by
      rw [← Int.emod_add_emod, ← hidx,
        show (D.idx k : ℤ) + 1 = D.len by exact_mod_cast hlast, Int.emod_self]
    rw [show D.idx (k + 1) = 0 by simp [HypData.idx, hmod], hlast, ← zero_add D.len, D.eps_per]
  · have hlt' : D.idx k + 1 < D.len := by omega
    have hmod : (k + 1) % D.len = ((D.idx k + 1 : ℕ) : ℤ) := by
      have h1mod : (1 : ℤ) % D.len = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [Int.add_emod, ← hidx, h1mod,
        show (D.idx k : ℤ) + 1 = ((D.idx k + 1 : ℕ) : ℤ) by push_cast; ring]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt')
    rw [show D.idx (k + 1) = D.idx k + 1 by rw [HypData.idx, hmod, Int.toNat_natCast]]

lemma HypData.idx_add_len {n : ℕ} (D : HypData n) (k : ℤ) :
    D.idx (k + D.len) = D.idx k := by
  simp [HypData.idx, Int.add_emod_right]

lemma HypData.idx_nat {n : ℕ} (D : HypData n) (s : ℕ) (hs : s < D.len) :
    D.idx s = s := by
  rw [HypData.idx, Int.emod_eq_of_lt (Int.natCast_nonneg s) (Int.ofNat_lt.mpr hs),
    Int.toNat_natCast]

def HypData.step {n : ℕ} (D : HypData n) (k : ℤ) : FG (n + 1) :=
  inlFG (D.g (D.idx k)) * hSigned n (D.eps (D.idx k))

lemma HypData.step_add_len {n : ℕ} (D : HypData n) (k : ℤ) :
    D.step (k + D.len) = D.step k := by
  simp [HypData.step, D.idx_add_len]

def HypData.prodSteps {n : ℕ} (D : HypData n) (start : ℤ) : ℕ → FG (n + 1)
  | 0 => 1
  | d + 1 => D.prodSteps start d * D.step (start + d)

def HypData.elem {n : ℕ} (D : HypData n) : FG (n + 1) :=
  D.prodSteps 0 D.len

def HypData.pref {n : ℕ} (D : HypData n) (k : ℤ) : FG (n + 1) :=
  if 0 ≤ k then D.prodSteps 0 k.toNat
  else (D.prodSteps k (-k).toNat)⁻¹

lemma HypData.prodSteps_add {n : ℕ} (D : HypData n) (a : ℤ) (d₁ d₂ : ℕ) :
    D.prodSteps a (d₁ + d₂) = D.prodSteps a d₁ * D.prodSteps (a + d₁) d₂ := by
  induction d₂ with
  | zero => simp [HypData.prodSteps]
  | succ d₂ ih =>
    change D.prodSteps a (d₁ + d₂) * D.step (a + ((d₁ + d₂ : ℕ) : ℤ)) =
      D.prodSteps a d₁ * (D.prodSteps (a + (d₁ : ℤ)) d₂ * D.step (a + (d₁ : ℤ) + (d₂ : ℤ)))
    rw [ih, mul_assoc]
    refine congrArg (fun t => D.prodSteps a d₁ * (D.prodSteps (a + (d₁ : ℤ)) d₂ * t))
      (congrArg D.step (by push_cast; ring))

lemma HypData.pref_zero {n : ℕ} (D : HypData n) : D.pref 0 = 1 := by
  simp [HypData.pref, HypData.prodSteps]

lemma HypData.pref_add_one {n : ℕ} (D : HypData n) (k : ℤ) :
    D.pref (k + 1) = D.pref k * D.step k := by
  by_cases hk : 0 ≤ k
  · have hk1 : 0 ≤ k + 1 := by omega
    have htn : (k + 1).toNat = k.toNat + 1 := by omega
    simp only [HypData.pref, if_pos hk, if_pos hk1, htn, HypData.prodSteps, zero_add,
      Int.toNat_of_nonneg hk]
  · push Not at hk
    by_cases hk1 : k = -1
    · subst hk1
      simp [HypData.pref, HypData.prodSteps]
    · have hk1_neg : ¬ (0 ≤ k + 1) := by omega
      obtain ⟨d, hd⟩ : ∃ d : ℕ, (-k).toNat = d + 1 := ⟨(-(k + 1)).toNat, by omega⟩
      have hd' : (-(k + 1)).toNat = d := by omega
      have hsplit : D.prodSteps k (d + 1) = D.step k * D.prodSteps (k + 1) d := by
        have := D.prodSteps_add k 1 d
        rw [Nat.add_comm 1 d] at this
        simpa [HypData.prodSteps] using this
      simp only [HypData.pref, if_neg (not_le.mpr hk), if_neg hk1_neg, hd, hd', hsplit,
        mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

lemma HypData.pref_add_nat {n : ℕ} (D : HypData n) (k : ℤ) (d : ℕ) :
    D.pref (k + d) = D.pref k * D.prodSteps k d := by
  induction d with
  | zero => simp [HypData.prodSteps]
  | succ d ih =>
    rw [Nat.cast_succ, ← add_assoc, D.pref_add_one, ih, HypData.prodSteps, mul_assoc]

lemma HypData.pref_add_len {n : ℕ} (D : HypData n) (k : ℤ) :
    D.pref (k + D.len) = D.elem * D.pref k := by
  suffices H : ∀ k : ℤ, D.pref (k + D.len) = D.elem * D.pref k from H k
  intro k
  induction k using Int.induction_on with
  | zero =>
    rw [zero_add, D.pref_zero, mul_one, HypData.pref, if_pos (Int.natCast_nonneg D.len),
      Int.toNat_natCast, HypData.elem]
  | succ m ih =>
    rw [show (m : ℤ) + 1 + D.len = ((m : ℤ) + D.len) + 1 by ring,
      D.pref_add_one, ih, D.step_add_len, D.pref_add_one, mul_assoc]
  | pred m ih =>
    have h1 := D.pref_add_one (-(m : ℤ) - 1 + D.len)
    rw [show -(m : ℤ) - 1 + D.len + 1 = -(m : ℤ) + D.len by ring, ih, D.step_add_len] at h1
    have h2 := D.pref_add_one (-(m : ℤ) - 1)
    rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring] at h2
    rw [h2, ← mul_assoc] at h1
    exact (mul_right_cancel h1).symm

lemma HypData.toWord_step {n : ℕ} (D : HypData n) (k : ℤ) :
    (D.step k).toWord = (inlFG (D.g (D.idx k))).toWord ++ [(Fin.last n, D.eps (D.idx k))] := by
  rw [HypData.step, toWord_mul_of_boundary, toWord_hSigned]
  intro p hp q hq hc
  rw [toWord_hSigned, List.head?_singleton, Option.mem_def, Option.some.injEq] at hq
  exact toWord_inlFG_ne_last _ (List.mem_of_getLast? hp) (hc.1.trans (congrArg Prod.fst hq.symm))

lemma HypData.prodSteps_getLast {n : ℕ} (D : HypData n) (a : ℤ) {d : ℕ} (hd : 0 < d) :
    (D.prodSteps a d).toWord.getLast? =
      some (Fin.last n, D.eps (D.idx (a + (d - 1 : ℕ)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  induction m with
  | zero =>
    simp [HypData.prodSteps, D.toWord_step]
  | succ m ih =>
    have hm : 0 < m + 1 := Nat.succ_pos m
    have hstep_w := D.toWord_step (a + (m + 1 : ℕ))
    have hstep_ne : (D.step (a + (m + 1 : ℕ))).toWord ≠ [] := by rw [hstep_w]; simp
    have hno : ∀ p ∈ (D.prodSteps a (m + 1)).toWord.getLast?,
        ∀ q ∈ (D.step (a + (m + 1 : ℕ))).toWord.head?, ¬ isCancelPair p q := by
      intro p hp q hq hc
      rw [ih hm, Option.mem_def, Option.some.injEq] at hp
      subst hp
      rw [hstep_w] at hq
      set k : ℤ := a + (m : ℕ)
      have hk1 : a + (m + 1 : ℕ) = k + 1 := by push_cast; ring
      rw [hk1] at hq
      by_cases hg1 : D.g (D.idx (k + 1)) = 1
      · simp only [hg1, map_one, FreeGroup.toWord_one, List.nil_append, List.head?_singleton,
          Option.mem_def, Option.some.injEq] at hq
        subst hq
        have heps : D.eps (D.idx k) = !(D.eps (D.idx k + 1)) := by
          rw [← D.eps_idx_add_one]; exact hc.2
        have hgne := D.no_cancel (D.idx k) heps
        rw [← D.g_idx_add_one] at hgne
        exact hgne hg1
      · have hne_g : (inlFG (D.g (D.idx (k + 1)))).toWord ≠ [] := fun h =>
          hg1 (inlFG_injective n (FreeGroup.toWord_eq_nil_iff.mp h))
        rw [List.head?_append_of_ne_nil _ hne_g] at hq
        exact toWord_inlFG_ne_last _ (List.mem_of_head? hq) hc.1.symm
    change (D.prodSteps a (m + 1) * D.step (a + (m + 1 : ℕ))).toWord.getLast? = _
    rw [toWord_mul_of_boundary hno, List.getLast?_append_of_ne_nil _ hstep_ne, hstep_w,
      List.getLast?_concat, Nat.succ_sub_one]

def HypData.vertAxis {n : ℕ} (D : HypData n) (k : ℤ) : CosetFG n :=
  QuotientGroup.mk (D.pref k)

def HypData.edgeAxis {n : ℕ} (D : HypData n) (k : ℤ) : FG (n + 1) :=
  if D.eps (D.idx k) then D.pref k * inlFG (D.g (D.idx k)) else D.pref (k + 1)

lemma HypData.vertAxis_zero {n : ℕ} (D : HypData n) : D.vertAxis 0 = baseCoset n := by
  simp [HypData.vertAxis, D.pref_zero, baseCoset]

lemma HypData.elem_smul_vertAxis {n : ℕ} (D : HypData n) (k : ℤ) :
    D.elem • D.vertAxis k = D.vertAxis (k + D.len) := by
  simp only [HypData.vertAxis, D.pref_add_len]; rfl

lemma HypData.elem_mul_edgeAxis {n : ℕ} (D : HypData n) (k : ℤ) :
    D.elem * D.edgeAxis k = D.edgeAxis (k + D.len) := by
  simp only [HypData.edgeAxis, D.idx_add_len]
  split_ifs
  · rw [D.pref_add_len, mul_assoc]
  · rw [show k + (D.len : ℤ) + 1 = (k + 1) + D.len by ring, D.pref_add_len]

lemma HypData.vertAxis_injective {n : ℕ} (D : HypData n) : Function.Injective D.vertAxis := by
  suffices H : ∀ k₁ k₂ : ℤ, k₁ < k₂ → D.vertAxis k₁ ≠ D.vertAxis k₂ by
    intro k₁ k₂ heq
    rcases lt_trichotomy k₁ k₂ with h | h | h
    · exact absurd heq (H k₁ k₂ h)
    · exact h
    · exact absurd heq.symm (H k₂ k₁ h)
  intro k₁ k₂ hlt heq
  obtain ⟨d, hd_pos, rfl⟩ : ∃ d : ℕ, 0 < d ∧ k₂ = k₁ + d :=
    ⟨(k₂ - k₁).toNat, by omega, by omega⟩
  rw [HypData.vertAxis, HypData.vertAxis, coset_eq_iff, D.pref_add_nat,
    inv_mul_cancel_left] at heq
  have hlast := D.prodSteps_getLast k₁ hd_pos
  exact (mem_range_inlFG_iff _).mp heq _ (List.mem_of_getLast? hlast) rfl

lemma HypData.edgeAxis_coset {n : ℕ} (D : HypData n) (k : ℤ) :
    (QuotientGroup.mk (D.edgeAxis k) : CosetFG n) =
      if D.eps (D.idx k) then D.vertAxis k else D.vertAxis (k + 1) := by
  simp only [HypData.edgeAxis]
  split_ifs
  · rw [HypData.vertAxis, coset_eq_iff, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one,
      ← map_inv]
    exact ⟨_, rfl⟩
  · rfl

lemma HypData.edgeAxis_injective {n : ℕ} (D : HypData n) : Function.Injective D.edgeAxis := by
  suffices H : ∀ k₁ k₂ : ℤ, k₁ < k₂ → D.edgeAxis k₁ ≠ D.edgeAxis k₂ by
    intro k₁ k₂ heq
    rcases lt_trichotomy k₁ k₂ with h | h | h
    · exact absurd heq (H k₁ k₂ h)
    · exact h
    · exact absurd heq.symm (H k₂ k₁ h)
  intro k₁ k₂ hlt heq
  have hc := congrArg (QuotientGroup.mk : FG (n + 1) → CosetFG n) heq
  rw [D.edgeAxis_coset, D.edgeAxis_coset] at hc
  cases he₁ : D.eps (D.idx k₁) <;> cases he₂ : D.eps (D.idx k₂) <;>
    simp only [he₁, he₂, Bool.false_eq_true, if_true, if_false] at hc
  · have := D.vertAxis_injective hc; omega
  · have hk : k₂ = k₁ + 1 := (D.vertAxis_injective hc).symm
    subst hk
    simp only [HypData.edgeAxis, he₁, he₂, Bool.false_eq_true, if_false, if_true] at heq
    have hg1 : D.g (D.idx (k₁ + 1)) = 1 :=
      inlFG_injective n (mul_left_cancel (heq.symm.trans (mul_one _).symm))
    rw [D.g_idx_add_one] at hg1
    have heps : D.eps (D.idx k₁) = !(D.eps (D.idx k₁ + 1)) := by
      rw [← D.eps_idx_add_one, he₁, he₂]; rfl
    exact D.no_cancel (D.idx k₁) heps hg1
  · have := D.vertAxis_injective hc; omega
  · have := D.vertAxis_injective hc; omega

lemma HypData.elem_no_coset_fix {n : ℕ} (D : HypData n) {r : ℕ} (hr : 0 < r) (c : CosetFG n) :
    (D.elem ^ r) • c ≠ c := by
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective c
  intro hfix
  have hmem : s⁻¹ * D.elem ^ r * s ∈ Set.range (inlFG (n := n)) := by
    have := coset_eq_iff.mp hfix.symm
    rwa [mul_assoc]
  -- Check isCycRed D.elem.toWord (or conjugate by inlFG (D.g 0)⁻¹ if D.g 0 ≠ 1)
  have hlast : D.elem.toWord.getLast? = some (Fin.last n, D.eps (D.len - 1)) := by
    have := D.prodSteps_getLast 0 D.len_pos
    have hidx : D.idx (0 + ((D.len - 1 : ℕ) : ℤ)) = D.len - 1 := by
      rw [zero_add]; exact D.idx_nat (D.len - 1) (Nat.sub_lt D.len_pos Nat.one_pos)
    rwa [hidx] at this
  have hcnt : 0 < lastCount D.elem.toWord :=
    List.countP_pos_iff.mpr ⟨_, List.mem_of_getLast? hlast, by simp⟩
  have hhead : ∃ q ∈ D.elem.toWord.head?,
      (D.g 0 = 1 ∧ q = (Fin.last n, D.eps 0)) ∨ (D.g 0 ≠ 1 ∧ q.1 ≠ Fin.last n) := by
    have hidx0 : D.idx 0 = 0 := D.idx_nat 0 D.len_pos
    have hflat : ∀ (a : ℤ) (d : ℕ), (D.prodSteps a d).toWord =
        (List.range d).flatMap (fun j : ℕ => (D.step (a + (j : ℤ))).toWord) := fun a d => by
      induction d with
      | zero => simp [HypData.prodSteps]
      | succ d ihd =>
        rcases d with _ | d'
        · simp [HypData.prodSteps]
        · have hbd : ∀ x ∈ (D.prodSteps a (d' + 1)).toWord.getLast?,
              ∀ y ∈ (D.step (a + ((d' + 1 : ℕ) : ℤ))).toWord.head?, ¬ isCancelPair x y := by
            intro x hx y hy hxy
            rw [D.prodSteps_getLast a (Nat.succ_pos d'), Option.mem_def, Option.some.injEq,
              Nat.succ_sub_one] at hx
            subst hx
            rw [D.toWord_step] at hy
            set k : ℤ := a + (d' : ℕ)
            have hk1 : a + ((d' + 1 : ℕ) : ℤ) = k + 1 := by push_cast; ring
            rw [hk1] at hy
            by_cases hgk : D.g (D.idx (k + 1)) = 1
            · simp [hgk] at hy; subst hy
              have he : D.eps (D.idx k) = !(D.eps (D.idx k + 1)) := by
                rw [← D.eps_idx_add_one]; exact hxy.2
              exact D.no_cancel (D.idx k) he (D.g_idx_add_one k ▸ hgk)
            · have hne' : (inlFG (D.g (D.idx (k + 1)))).toWord ≠ [] := fun h =>
                hgk (inlFG_injective n (FreeGroup.toWord_eq_nil_iff.mp h))
              rw [List.head?_append_of_ne_nil _ hne'] at hy
              exact toWord_inlFG_ne_last _ (List.mem_of_head? hy) hxy.1.symm
          rw [HypData.prodSteps, toWord_mul_of_boundary hbd, ihd]
          conv_rhs => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero D.len_pos.ne'
    have hword : D.elem.toWord = (D.step 0).toWord ++
        ((List.range t).map Nat.succ).flatMap (fun j : ℕ => (D.step (0 + (j : ℤ))).toWord) := by
      change (D.prodSteps 0 D.len).toWord = _
      rw [hflat 0 D.len, ht, List.range_succ_eq_map, List.flatMap_cons, Nat.cast_zero, add_zero]
    have hst0_ne : (D.step 0).toWord ≠ [] := by rw [D.toWord_step]; simp
    rw [hword, List.head?_append_of_ne_nil _ hst0_ne, D.toWord_step 0, hidx0]
    by_cases hg0 : D.g 0 = 1
    · simp [hg0]
    · have hne' : (inlFG (D.g 0)).toWord ≠ [] := fun h =>
        hg0 (inlFG_injective n (FreeGroup.toWord_eq_nil_iff.mp h))
      rw [List.head?_append_of_ne_nil _ hne']
      obtain ⟨q, _, hq⟩ := List.exists_cons_of_ne_nil hne'
      rw [hq]
      exact ⟨q, rfl, Or.inr ⟨hg0,
        toWord_inlFG_ne_last _ (by rw [hq]; exact List.mem_cons_self)⟩⟩
  have hcyc : isCycRed D.elem.toWord := ⟨D.elem.isReduced_toWord, fun p hp q hq hc => by
    rw [hlast, Option.mem_def, Option.some.injEq] at hq; subst hq
    rcases hhead with ⟨p', hp', ⟨hg0, hp'eq⟩ | ⟨_, hne_last⟩⟩
    · have hpp : p = p' := Option.some.inj (hp.symm.trans hp')
      have hc2 : D.eps 0 = !(D.eps (D.len - 1)) := by
        have := hc.2; rwa [hpp, hp'eq] at this
      have hc2' : D.eps (D.len - 1) = !(D.eps 0) := by rw [hc2, Bool.not_not]
      have hno : D.eps (D.len - 1) = !(D.eps 0) → D.g 0 ≠ 1 := by
        have h0 := D.no_cancel (D.len - 1)
        have hsub1 : D.len - 1 + 1 = D.len := Nat.sub_add_cancel D.len_pos
        have he : D.eps (D.len - 1 + 1) = D.eps 0 := by
          rw [hsub1, ← zero_add D.len, D.eps_per]
        have hg : D.g (D.len - 1 + 1) = D.g 0 := by
          rw [hsub1, ← zero_add D.len, D.g_per]
        rwa [he, hg] at h0
      exact hno hc2' hg0
    · have hpp : p = p' := Option.some.inj (hp.symm.trans hp')
      exact hne_last (hpp ▸ hc.1)⟩
  exact conj_pow_not_mem_inlFG hcyc hcnt hr s⁻¹ (by simpa [mul_assoc] using hmem)

def HypData.rotate {n : ℕ} (D : HypData n) (j : ℕ) : HypData n where
  len := D.len
  len_pos := D.len_pos
  g k := D.g (k + j)
  eps k := D.eps (k + j)
  g_per k := by rw [show k + D.len + j = (k + j) + D.len by omega, D.g_per]
  eps_per k := by rw [show k + D.len + j = (k + j) + D.len by omega, D.eps_per]
  no_cancel k h := by
    rw [show k + 1 + j = (k + j) + 1 by omega] at h ⊢
    exact D.no_cancel (k + j) h

lemma HypData.rotate_elem {n : ℕ} (D : HypData n) (j : ℕ) :
    (D.rotate j).elem = (D.pref j)⁻¹ * D.elem * D.pref j := by
  have hstep_rot : ∀ s : ℕ, s < D.len → (D.rotate j).step s = D.step ((j : ℤ) + s) := by
    intro s hs
    have hidx1 : (D.rotate j).idx s = s := (D.rotate j).idx_nat s hs
    have hper_g : ∀ m : ℕ, D.g (m % D.len) = D.g m := fun m => by
      conv_rhs => rw [← Nat.mod_add_div m D.len]
      generalize m / D.len = q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show m % D.len + D.len * (q + 1) = (m % D.len + D.len * q) + D.len by ring,
          D.g_per, ih]
    have hper_e : ∀ m : ℕ, D.eps (m % D.len) = D.eps m := fun m => by
      conv_rhs => rw [← Nat.mod_add_div m D.len]
      generalize m / D.len = q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show m % D.len + D.len * (q + 1) = (m % D.len + D.len * q) + D.len by ring,
          D.eps_per, ih]
    have hidx2 : D.idx ((j : ℤ) + s) = (s + j) % D.len := by
      rw [HypData.idx, show (j : ℤ) + s = ((s + j : ℕ) : ℤ) by push_cast; ring,
        ← Int.natCast_emod, Int.toNat_natCast]
    rw [HypData.step, HypData.step, hidx1, hidx2, hper_g, hper_e]; rfl
  have hprod : ∀ d : ℕ, d ≤ D.len → (D.rotate j).prodSteps 0 d = D.prodSteps j d := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      simp only [HypData.prodSteps, ih (Nat.le_of_succ_le hd), zero_add,
        hstep_rot d (Nat.lt_of_succ_le hd)]
  change (D.rotate j).prodSteps 0 D.len = _
  rw [hprod D.len le_rfl]
  have := D.pref_add_nat j D.len
  rw [D.pref_add_len] at this
  rw [mul_assoc]
  exact eq_inv_mul_of_mul_eq this.symm

def toSyllables {n : ℕ} : List (Fin (n + 1) × Bool) → List (FG n × Bool)
  | [] => []
  | (i, b) :: rest =>
    if h : i = Fin.last n then
      (1, b) :: toSyllables rest
    else
      let i' : Fin n :=
        ⟨i.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2) (fun he => h (Fin.ext he))⟩
      match toSyllables rest with
      | [] => []
      | (g, c) :: ss => (FreeGroup.mk [(i', b)] * g, c) :: ss

lemma toSyllables_cons_ne {n : ℕ} (i : Fin (n + 1)) (b : Bool) (rest : List (Fin (n + 1) × Bool))
    (hi : i ≠ Fin.last n) (g0 : FG n) (c0 : Bool) (ss' : List (FG n × Bool))
    (hss' : toSyllables rest = (g0, c0) :: ss') :
    toSyllables ((i, b) :: rest) =
      (FreeGroup.mk [(⟨i.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2)
        (fun he => hi (Fin.ext he))⟩, b)] * g0, c0) :: ss' := by
  unfold toSyllables
  rw [dif_neg hi, hss']

lemma takeWhile_toSyllables_fst {n : ℕ} : ∀ (l : List (Fin (n + 1) × Bool))
    (hne : toSyllables l ≠ []),
    FreeGroup.mk (l.takeWhile (fun x => x.1 != Fin.last n)) =
      inlFG ((toSyllables l)[0]'(List.length_pos_iff.mpr hne)).1 := by
  intro l
  induction l with
  | nil => intro h; simp [toSyllables] at h
  | cons x xs ihx =>
    rcases x with ⟨xi, xb⟩
    intro hne
    by_cases hxi : xi = Fin.last n
    · subst hxi
      have hts : toSyllables ((Fin.last n, xb) :: xs) = (1, xb) :: toSyllables xs := by
        simp [toSyllables]
      rw [List.takeWhile_cons_of_neg (by simp)]
      simp only [hts, List.getElem_cons_zero, map_one]; rfl
    · have hne_x : toSyllables xs ≠ [] := fun h0 => hne (by
        unfold toSyllables; rw [dif_neg hxi, h0])
      obtain ⟨⟨gx, cx⟩, ssx, hssx⟩ := List.exists_cons_of_ne_nil hne_x
      have ih0 := ihx hne_x
      simp only [hssx, List.getElem_cons_zero] at ih0
      have hts := toSyllables_cons_ne xi xb xs hxi gx cx ssx hssx
      have hxc : (⟨xi.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ xi.2)
          (fun he => hxi (Fin.ext he))⟩ : Fin n).castSucc = xi := Fin.ext rfl
      rw [List.takeWhile_cons_of_pos (by simp [hxi]), mk_single_mul, ih0]
      simp only [hts, List.getElem_cons_zero, map_mul, inlFG_mk_single, hxc]

lemma toSyllables_spec {n : ℕ} : ∀ (w : List (Fin (n + 1) × Bool)),
    (∃ b, w.getLast? = some (Fin.last n, b)) →
    let ss := toSyllables w
    ss ≠ [] ∧
    FreeGroup.mk w = (ss.map (fun s => inlFG s.1 * hSigned n s.2)).prod ∧
    (FreeGroup.IsReduced w →
      ∀ k, k + 1 < ss.length →
        ∀ h1 : k < ss.length, ∀ h2 : k + 1 < ss.length,
          (ss[k]'h1).2 = !((ss[k + 1]'h2).2) → (ss[k + 1]'h2).1 ≠ 1) := by
  intro w
  induction w with
  | nil => rintro ⟨_, h⟩; simp at h
  | cons p rest ih =>
    rcases p with ⟨i, b⟩
    rintro ⟨blast, hlast⟩
    by_cases hi : i = Fin.last n
    · subst hi
      have hts_cons : toSyllables ((Fin.last n, b) :: rest) = (1, b) :: toSyllables rest := by
        simp [toSyllables]
      rcases rest with _ | ⟨q, rs⟩
      · dsimp only
        rw [hts_cons, show toSyllables ([] : List (Fin (n + 1) × Bool)) = [] from rfl]
        refine ⟨List.cons_ne_nil _ _, by simp [hSigned], fun _ k hk => by simp at hk⟩
      · dsimp only
        rw [hts_cons]
        have hrlast : (q :: rs).getLast? = some (Fin.last n, blast) := by
          rwa [List.getLast?_cons_cons] at hlast
        obtain ⟨hne, hprod, hnoc⟩ := ih ⟨blast, hrlast⟩
        refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
        · rw [mk_single_mul, hprod, List.map_cons, List.prod_cons, map_one, one_mul]; rfl
        · intro hred k hk h1 h2 heps
          rcases k with _ | k'
          · have hch := (isReduced_iff_adj _).mp hred
            have hnot : ¬ isCancelPair (Fin.last n, b) q := (List.isChain_cons_cons.mp hch).1
            rcases q with ⟨qi, qb⟩
            by_cases hqi : qi = Fin.last n
            · subst hqi
              have hts_q : toSyllables ((Fin.last n, qb) :: rs) = (1, qb) :: toSyllables rs := by
                simp [toSyllables]
              simp only [hts_q, List.getElem_cons_zero, List.getElem_cons_succ] at heps
              exact absurd ⟨rfl, heps⟩ hnot
            · let qi' : Fin n := ⟨qi.1,
                Nat.lt_of_le_of_ne (Nat.le_of_lt_succ qi.2) (fun he => hqi (Fin.ext he))⟩
              have hne_rs : toSyllables rs ≠ [] := by
                intro h0
                apply hne
                simp [toSyllables, hqi, h0]
              obtain ⟨⟨g0, c0⟩, ss', hss'⟩ := List.exists_cons_of_ne_nil hne_rs
              have hts_q : toSyllables ((qi, qb) :: rs) =
                  (FreeGroup.mk [(qi', qb)] * g0, c0) :: ss' :=
                toSyllables_cons_ne qi qb rs hqi g0 c0 ss' hss'
              change ((toSyllables ((qi, qb) :: rs))[0]'(by simpa using h2)).1 ≠ 1
              simp only [hts_q, List.getElem_cons_zero]
              intro h1eq
              have hinv : inlFG g0 = FreeGroup.mk [(qi, !qb)] := by
                have hg0eq : g0 = (FreeGroup.mk [(qi', qb)])⁻¹ := eq_inv_of_mul_eq_one_right h1eq
                have hcast : qi'.castSucc = qi := Fin.ext rfl
                rw [hg0eq, mk_single_inv, inlFG_mk_single, hcast]
              let notLast : Fin (n + 1) × Bool → Bool := fun x => x.1 != Fin.last n
              have hpre_eq : FreeGroup.mk (rs.takeWhile notLast) = inlFG g0 := by
                have := takeWhile_toSyllables_fst rs hne_rs
                simpa only [hss', List.getElem_cons_zero] using this
              have hpre_red : FreeGroup.IsReduced (rs.takeWhile notLast) := by
                have h1' := ((isReduced_iff_adj _).mp hred).tail.tail
                rw [← List.takeWhile_append_dropWhile (p := notLast) (l := rs)] at h1'
                exact (isReduced_iff_adj _).mpr h1'.left_of_append
              have hpre_w : rs.takeWhile notLast = [(qi, !qb)] := by
                have := congrArg FreeGroup.toWord (hpre_eq.trans hinv)
                rwa [toWord_mk_of_isReduced hpre_red,
                  toWord_mk_of_isReduced (isReduced_single _)] at this
              rcases rs with _ | ⟨r1, rs1⟩
              · simp at hpre_w
              · by_cases hr1 : r1.1 = Fin.last n
                · rw [List.takeWhile_cons_of_neg (by simp [notLast, hr1])] at hpre_w
                  simp at hpre_w
                · rw [List.takeWhile_cons_of_pos (by simp [notLast, hr1])] at hpre_w
                  have hr1_eq : r1 = (qi, !qb) := (List.cons.inj hpre_w).1
                  have hnot2 := (List.isChain_cons_cons.mp hch.tail).1
                  rw [hr1_eq] at hnot2
                  exact hnot2 ⟨rfl, by simp⟩
          · have hred' : FreeGroup.IsReduced (q :: rs) :=
              (isReduced_iff_adj _).mp hred |>.tail |> (isReduced_iff_adj _).mpr
            have h1' : k' < (toSyllables (q :: rs)).length := Nat.lt_of_succ_lt_succ h1
            have h2' : k' + 1 < (toSyllables (q :: rs)).length := Nat.lt_of_succ_lt_succ h2
            exact hnoc hred' k' h2' h1' h2' heps
    · let i' : Fin n :=
      ⟨i.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2) (fun he => hi (Fin.ext he))⟩
      have hic : i'.castSucc = i := Fin.ext rfl
      have hrest_ne : rest ≠ [] := fun hr => by
        simp [hr, List.getLast?_singleton] at hlast; exact hi hlast.1
      have hrlast : rest.getLast? = some (Fin.last n, blast) := by
        rwa [List.getLast?_cons_of_ne_nil hrest_ne] at hlast
      obtain ⟨hne, hprod, hnoc⟩ := ih ⟨blast, hrlast⟩
      obtain ⟨⟨g0, c0⟩, ss', hss'⟩ := List.exists_cons_of_ne_nil hne
      have hts : toSyllables ((i, b) :: rest) = (FreeGroup.mk [(i', b)] * g0, c0) :: ss' :=
        toSyllables_cons_ne i b rest hi g0 c0 ss' hss'
      have hinl_i : inlFG (FreeGroup.mk [(i', b)]) = FreeGroup.mk [(i, b)] := by
        rw [inlFG_mk_single, hic]
      refine ⟨by simp [hts], ?_, ?_⟩
      · rw [hts, mk_single_mul, hprod, hss', List.map_cons, List.prod_cons,
          List.map_cons, List.prod_cons, map_mul, hinl_i]
        simp only [mul_assoc]
      · intro hred k hk h1 h2 heps
        have hred' : FreeGroup.IsReduced rest :=
          (isReduced_iff_adj rest).mpr ((isReduced_iff_adj _).mp hred).tail
        have hlen_eq : (toSyllables ((i, b) :: rest)).length = (toSyllables rest).length := by
          simp [hts, hss']
        have h1' : k < (toSyllables rest).length := hlen_eq ▸ h1
        have h2' : k + 1 < (toSyllables rest).length := hlen_eq ▸ h2
        have hfst_snd : ((toSyllables ((i, b) :: rest))[k]'h1).2 =
            ((toSyllables rest)[k]'h1').2 := by
          cases k <;> simp [hts, hss']
        have hsnd_eq : (toSyllables ((i, b) :: rest))[k + 1]'h2 =
            (toSyllables rest)[k + 1]'h2' := by
          simp [hts, hss']
        rw [hsnd_eq]
        rw [hfst_snd, hsnd_eq] at heps
        exact hnoc hred' k h2' h1' h2' heps

/-- Every nontrivial element of `FG (n + 1)` is conjugate either to `inlFG g` (`g ≠ 1`) or to
`D.elem` for some `D : HypData n`. -/
lemma trichotomy_conj {n : ℕ} (u : FG (n + 1)) (hu : u ≠ 1) :
    (∃ (g : FG n) (s : FG (n + 1)), g ≠ 1 ∧ s * u * s⁻¹ = inlFG g) ∨
    (∃ (D : HypData n) (s : FG (n + 1)), s * u * s⁻¹ = D.elem) := by
  obtain ⟨v, s, hs, hvne, hvcyc⟩ := exists_conj_cycRed u hu
  by_cases hmem : v ∈ Set.range (inlFG (n := n))
  · left
    obtain ⟨g, hg⟩ := hmem
    refine ⟨g, s, fun h1 => ?_, hs.trans hg.symm⟩
    rw [h1, map_one] at hg
    exact hvne (by simp [hg.symm])
  · right
    -- Rotate v by its trailing `≠ Fin.last n` suffix so it ends with `Fin.last n`
    let isOld : Fin (n + 1) × Bool → Bool := fun p => p.1 != Fin.last n
    let tail := (v.toWord.reverse.takeWhile isOld).reverse
    let head := (v.toWord.reverse.dropWhile isOld).reverse
    have hsplit : v.toWord = head ++ tail := by
      have h0 := congrArg List.reverse
        (List.takeWhile_append_dropWhile (p := isOld) (l := v.toWord.reverse))
      rw [List.reverse_append, List.reverse_reverse] at h0
      exact h0.symm
    have hhas : ∃ p ∈ v.toWord, p.1 = Fin.last n := by
      by_contra hno
      exact hmem ((mem_range_inlFG_iff v).mpr fun p hp h => hno ⟨p, hp, h⟩)
    have htail_all : ∀ p ∈ tail, p.1 ≠ Fin.last n := fun p hp => by
      simp only [tail, List.mem_reverse] at hp
      simpa [isOld] using List.mem_takeWhile_imp hp
    have hhead_ne : head ≠ [] := fun hnil => by
      rcases hhas with ⟨p, hp, hpl⟩
      rw [hsplit, hnil, List.nil_append] at hp
      exact htail_all p hp hpl
    have hhead_last : ∃ b, head.getLast? = some (Fin.last n, b) := by
      have hrne : v.toWord.reverse.dropWhile isOld ≠ [] := fun h => hhead_ne (by simp [head, h])
      have hnot := List.head_dropWhile_not isOld hrne
      set q := (v.toWord.reverse.dropWhile isOld).head hrne
      have hq1 : q.1 = Fin.last n := by simpa [isOld] using hnot
      refine ⟨q.2, ?_⟩
      have h1 : head.getLast? = (v.toWord.reverse.dropWhile isOld).head? :=
        List.getLast?_reverse
      rw [h1, List.head?_eq_some_head hrne]
      exact congrArg some (Prod.ext hq1 rfl)
    let w := tail ++ head
    have hw_red : FreeGroup.IsReduced w := by
      have hch := (isReduced_iff_adj _).mp hvcyc.1
      rw [hsplit] at hch
      refine isReduced_append_of_boundary ((isReduced_iff_adj tail).mpr hch.right_of_append)
        ((isReduced_iff_adj head).mpr hch.left_of_append) fun p hp q hq => ?_
      have htne : tail ≠ [] := ne_nil_of_getLast?_mem hp
      have hplast : p ∈ v.toWord.getLast? := by
        rw [hsplit, List.getLast?_append_of_ne_nil _ htne]; exact hp
      have hqhead : q ∈ v.toWord.head? := by
        rw [hsplit, List.head?_append_of_ne_nil _ hhead_ne]; exact hq
      exact fun hc => hvcyc.2 q hqhead p hplast (isCancelPair_symm hc)
    have hw_last : ∃ b, w.getLast? = some (Fin.last n, b) := by
      rcases hhead_last with ⟨b, hb⟩
      exact ⟨b, by rw [List.getLast?_append_of_ne_nil _ hhead_ne, hb]⟩
    have hw_conj : FreeGroup.mk tail * v * (FreeGroup.mk tail)⁻¹ = FreeGroup.mk w := by
      have hv_eq : v = FreeGroup.mk head * FreeGroup.mk tail := by
        conv_lhs => rw [← FreeGroup.mk_toWord (x := v), hsplit, ← FreeGroup.mul_mk]
      rw [hv_eq, ← mul_assoc, mul_inv_cancel_right, FreeGroup.mul_mk]
    have hw_cyc : isCycRed w := ⟨hw_red, fun p hp q hq => by
      by_cases htne : tail = []
      · simp only [w, htne, List.nil_append] at hp hq
        have hsplit' : v.toWord = head := by rw [hsplit, htne, List.append_nil]
        rw [← hsplit'] at hp hq
        exact hvcyc.2 p hp q hq
      · have hpt : p ∈ tail.head? := by rwa [List.head?_append_of_ne_nil _ htne] at hp
        have hqh : q ∈ head.getLast? := by rwa [List.getLast?_append_of_ne_nil _ hhead_ne] at hq
        have hch := (isReduced_iff_adj _).mp hvcyc.1
        rw [hsplit] at hch
        obtain ⟨a, as, has⟩ := List.exists_cons_of_ne_nil htne
        have hpa : p = a := by rw [has, List.head?_cons] at hpt; exact Option.some.inj hpt.symm
        have hql : q = head.getLast hhead_ne :=
          Option.some.inj (hqh.symm.trans (List.getLast?_eq_some_getLast hhead_ne))
        rw [← List.dropLast_append_getLast hhead_ne, has, List.append_assoc] at hch
        have hnot := (List.isChain_cons_cons.mp hch.right_of_append).1
        rw [hpa, hql]
        exact fun hc => hnot (isCancelPair_symm hc)⟩
    let ss := toSyllables w
    obtain ⟨hss_ne, hss_prod, hss_noc⟩ := toSyllables_spec w hw_last
    have hL : 0 < ss.length := List.length_pos_iff.mpr hss_ne
    let D : HypData n :=
      { len := ss.length
        len_pos := hL
        g := fun k => (ss[k % ss.length]'(Nat.mod_lt k hL)).1
        eps := fun k => (ss[k % ss.length]'(Nat.mod_lt k hL)).2
        g_per := fun k => by simp [Nat.add_mod_right]
        eps_per := fun k => by simp [Nat.add_mod_right]
        no_cancel := fun k heps => by
          by_cases hwrap : k % ss.length + 1 = ss.length
          · have hmod1 : (k + 1) % ss.length = 0 := by
              rw [Nat.add_mod]
              by_cases h1 : ss.length = 1
              · rw [h1, Nat.mod_one]
              · rw [Nat.mod_eq_of_lt (show 1 < ss.length by omega), hwrap, Nat.mod_self]
            simp only [hmod1] at heps ⊢
            intro hg0
            have hlast_eq : w.getLast? =
                some (Fin.last n, (ss[k % ss.length]'(Nat.mod_lt k hL)).2) := by
              rcases hw_last with ⟨b, hb⟩
              have hget : ∀ (l : List (Fin (n + 1) × Bool)) (b : Bool),
                  l.getLast? = some (Fin.last n, b) →
                  ∀ hne' : toSyllables l ≠ [],
                  ((toSyllables l).getLast hne').2 = b := by
                intro l
                induction l with
                | nil => intro _ h; simp at h
                | cons x xs ihx =>
                  rcases x with ⟨xi, xb⟩
                  intro b hlb hne'
                  by_cases hxi : xi = Fin.last n
                  · subst hxi
                    rcases xs with _ | ⟨y, ys⟩
                    · simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlb
                      simp [toSyllables, hlb.2]
                    · have hyl : (y :: ys).getLast? = some (Fin.last n, b) := by
                        rwa [List.getLast?_cons_cons] at hlb
                      have hne_y := (toSyllables_spec (y :: ys) ⟨b, hyl⟩).1
                      have hts_c : toSyllables ((Fin.last n, xb) :: y :: ys) =
                          (1, xb) :: toSyllables (y :: ys) := by simp [toSyllables]
                      have hgl : (toSyllables ((Fin.last n, xb) :: y :: ys)).getLast hne' =
                          (toSyllables (y :: ys)).getLast hne_y := by
                        simp only [hts_c, List.getLast_cons hne_y]
                      rw [hgl]; exact ihx b hyl hne_y
                  · have hxs_ne : xs ≠ [] := fun h => by simp [h] at hlb; exact hxi hlb.1
                    have hxl : xs.getLast? = some (Fin.last n, b) := by
                      rwa [List.getLast?_cons_of_ne_nil hxs_ne] at hlb
                    have hne_x := (toSyllables_spec xs ⟨b, hxl⟩).1
                    obtain ⟨⟨gx, cx⟩, ssx, hssx⟩ := List.exists_cons_of_ne_nil hne_x
                    have := ihx b hxl hne_x
                    have hts_x := toSyllables_cons_ne xi xb xs hxi gx cx ssx hssx
                    simp only [hts_x]
                    simp only [hssx] at this
                    rcases ssx with _ | ⟨z, zs⟩ <;> simpa using this
              have hb_eq := hget w b hb hss_ne
              rw [List.getLast_eq_getElem] at hb_eq
              have hidx_eq : ss.length - 1 = k % ss.length := by omega
              rw [hb, ← hb_eq]
              exact congrArg (fun t => some (Fin.last n, t))
                (congrArg Prod.snd (by simp [ss, hidx_eq]))
            have hhead_eq : w.head? = some (Fin.last n, (ss[0]'hL).2) := by
              have hpre_prod : FreeGroup.mk (w.takeWhile isOld) = inlFG (ss[0]'hL).1 :=
                takeWhile_toSyllables_fst w hss_ne
              have hpre_red : FreeGroup.IsReduced (w.takeWhile isOld) := by
                have hch := (isReduced_iff_adj w).mp hw_red
                rw [← List.takeWhile_append_dropWhile (p := isOld) (l := w)] at hch
                exact (isReduced_iff_adj _).mpr hch.left_of_append
              rw [hg0, map_one] at hpre_prod
              have hpre_nil : w.takeWhile isOld = [] := by
                have := congrArg FreeGroup.toWord hpre_prod
                rwa [toWord_mk_of_isReduced hpre_red, FreeGroup.toWord_one] at this
              rcases hw_cons : w with _ | ⟨⟨xi, xb⟩, xs⟩
              · simp [hw_cons] at hlast_eq
              · rw [hw_cons] at hpre_nil
                have hxi : xi = Fin.last n := by
                  by_contra hne'; simp [isOld, hne'] at hpre_nil
                subst hxi
                have hs0 : (ss[0]'hL).2 = xb := by
                  change ((toSyllables w)[0]'_).2 = xb
                  simp [hw_cons, toSyllables]
                simp [hs0]
            exact hw_cyc.2 _ hhead_eq _ hlast_eq ⟨rfl, by rw [heps, Bool.not_not]⟩
          · have hkmod : k % ss.length < ss.length := Nat.mod_lt k hL
            have hlt' : k % ss.length + 1 < ss.length := by omega
            have hmod1 : (k + 1) % ss.length = k % ss.length + 1 := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < ss.length by omega),
                Nat.mod_eq_of_lt hlt']
            simp only [hmod1] at heps ⊢
            exact hss_noc hw_red (k % ss.length) hlt' hkmod hlt' heps }
    have hD_elem : D.elem = FreeGroup.mk w := by
      rw [hss_prod]
      have hprod_eq : ∀ d : ℕ, d ≤ ss.length →
          D.prodSteps 0 d = ((ss.take d).map (fun s => inlFG s.1 * hSigned n s.2)).prod := by
        intro d
        induction d with
        | zero => intro _; simp [HypData.prodSteps]
        | succ d ih =>
          intro hd
          have hd' : d < ss.length := Nat.lt_of_succ_le hd
          rw [HypData.prodSteps, ih hd'.le, List.take_succ_eq_append_getElem hd',
            List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
          congr 1
          have hidx : D.idx (0 + (d : ℤ)) = d := by rw [zero_add]; exact D.idx_nat d hd'
          rw [HypData.step, hidx]
          simp only [D, Nat.mod_eq_of_lt hd']
      change D.prodSteps 0 ss.length = _
      rw [hprod_eq ss.length le_rfl, List.take_length]
    refine ⟨D, FreeGroup.mk tail * s, ?_⟩
    rw [hD_elem, ← hw_conj, ← hs]; group

/-! ### Abstract Bass-Serre support collapse lemmas -/

lemma elliptic_support_subset {n : ℕ} [DecidableEq (CosetFG n)] {g : FG n} (hg : g ≠ 1)
    (supp : Finset (Block n))
    (hinv : ∀ b : Block n, b ≠ (Sum.inl (baseCoset n) : Block n) →
      (b ∈ supp ↔ (inlFG g)⁻¹ • b ∈ supp)) :
    ∀ b ∈ supp, b = (Sum.inl (baseCoset n) : Block n) := by
  intro b hb
  by_contra hne
  have horb : ∀ r : ℕ, ((inlFG g)⁻¹ ^ r) • b ∈ supp := fun r => by
    induction r with
    | zero => rwa [pow_zero, one_smul]
    | succ r ih =>
      rw [pow_succ', mul_smul]
      have hne_r : ((inlFG g)⁻¹ ^ r) • b ≠ (Sum.inl (baseCoset n) : Block n) := by
        intro heq
        apply hne
        have := congrArg (((inlFG g) ^ r) • ·) heq
        simp only [← mul_smul, inv_pow, mul_inv_cancel, one_smul] at this
        rw [this, ← map_pow]
        change Sum.inl (inlFG (g ^ r) • baseCoset n) = Sum.inl (baseCoset n)
        rw [smul_baseCoset_eq_baseCoset_iff.mpr ⟨g ^ r, rfl⟩]
      exact (hinv _ hne_r).mp ih
  have hnot_inj : ¬ Function.Injective (fun r : ℕ => ((inlFG g)⁻¹ ^ r) • b) := fun hinj => by
    have hcard := Fintype.card_le_of_injective
      (fun i : Fin (supp.card + 1) => (⟨_, horb i.1⟩ : ↥supp))
      (fun i j h => Fin.ext (hinj (congrArg Subtype.val h)))
    simp at hcard
  have hex : ∃ i j : ℕ, i < j ∧ ((inlFG g)⁻¹ ^ i) • b = ((inlFG g)⁻¹ ^ j) • b := by
    by_contra hno
    apply hnot_inj
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (fun he => hno ⟨i, j, h, he⟩)
    · exact h
    · exact absurd hij.symm (fun he => hno ⟨j, i, h, he⟩)
  rcases hex with ⟨i, j, hij, heq⟩
  have hpow_cancel : (inlFG g ^ j) * ((inlFG g)⁻¹ ^ i) = inlFG (g ^ (j - i)) := by
    have hji : j - i + i = j := Nat.sub_add_cancel hij.le
    conv_lhs => rw [← hji, pow_add, mul_assoc, inv_pow, mul_inv_cancel, mul_one, ← map_pow]
  have hfix : (inlFG (g ^ (j - i))) • b = b := by
    have h0 : (inlFG g ^ j) • ((inlFG g)⁻¹ ^ i • b) = (inlFG g ^ j) • ((inlFG g)⁻¹ ^ j • b) :=
      congrArg ((inlFG g ^ j) • ·) heq
    rw [← mul_smul, ← mul_smul, hpow_cancel, inv_pow,
      mul_inv_cancel, one_smul] at h0
    exact h0
  rcases b with c | w
  · obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective c
    have hs : s ∉ Set.range (inlFG (n := n)) := fun ⟨g₀, hg₀⟩ => hne (by
      rw [← hg₀]; congr 1
      exact (coset_eq_iff.mpr ⟨g₀, by rw [inv_one, one_mul]⟩).symm)
    have hfix' : (QuotientGroup.mk (inlFG (g ^ (j - i)) * s) : CosetFG n) = QuotientGroup.mk s :=
      Sum.inl.inj hfix
    have hmem : s⁻¹ * inlFG (g ^ (j - i)) * s ∈ Set.range (inlFG (n := n)) := by
      rw [mul_assoc]; exact coset_eq_iff.mp hfix'.symm
    exact conj_inlFG_not_mem_inlFG hg (Nat.sub_pos_of_lt hij) hs hmem
  · have hfix' : inlFG (g ^ (j - i)) * w = w := Sum.inr.inj hfix
    have h1 : g ^ (j - i) = 1 :=
      inlFG_injective n (mul_right_cancel (hfix'.trans (one_mul w).symm))
    exact freeGroup_pow_ne_one hg (Nat.sub_pos_of_lt hij) h1

noncomputable def HypData.pathBlocks {n : ℕ} [DecidableEq (CosetFG n)]
    (D : HypData n) : Finset (Block n) :=
  ((Finset.range (D.len + 1)).image (fun s : ℕ => (Sum.inl (D.vertAxis s) : Block n))) ∪
  ((Finset.range D.len).image (fun s : ℕ => (Sum.inr (D.edgeAxis s) : Block n)))

lemma mem_pathBlocks_inl {n : ℕ} [DecidableEq (CosetFG n)] (D : HypData n) (c : CosetFG n) :
    (Sum.inl c : Block n) ∈ D.pathBlocks ↔ ∃ s < D.len + 1, D.vertAxis s = c := by
  change (Sum.inl c : Block n) ∈
    ((Finset.range (D.len + 1)).image (fun s : ℕ => (Sum.inl (D.vertAxis s) : Block n))) ∪
    ((Finset.range D.len).image (fun s : ℕ => (Sum.inr (D.edgeAxis s) : Block n))) ↔ _
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨s, hs, h⟩ | ⟨s, _, h⟩)
    · exact ⟨s, Finset.mem_range.mp hs, Sum.inl.inj h⟩
    · exact nomatch h
  · rintro ⟨s, hs, rfl⟩
    exact Or.inl ⟨s, Finset.mem_range.mpr hs, rfl⟩

lemma mem_pathBlocks_inr {n : ℕ} [DecidableEq (CosetFG n)] (D : HypData n) (w : FG (n + 1)) :
    (Sum.inr w : Block n) ∈ D.pathBlocks ↔ ∃ s < D.len, D.edgeAxis s = w := by
  change (Sum.inr w : Block n) ∈
    ((Finset.range (D.len + 1)).image (fun s : ℕ => (Sum.inl (D.vertAxis s) : Block n))) ∪
    ((Finset.range D.len).image (fun s : ℕ => (Sum.inr (D.edgeAxis s) : Block n))) ↔ _
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨s, _, h⟩ | ⟨s, hs, h⟩)
    · exact nomatch h
    · exact ⟨s, Finset.mem_range.mp hs, Sum.inr.inj h⟩
  · rintro ⟨s, hs, rfl⟩
    exact Or.inr ⟨s, Finset.mem_range.mpr hs, rfl⟩

lemma hyperbolic_support_subset {n : ℕ} [DecidableEq (CosetFG n)] (D : HypData n)
    (supp : Finset (Block n))
    (hinv : ∀ b : Block n, b ∉ D.pathBlocks → (b ∈ supp ↔ D.elem⁻¹ • b ∈ supp)) :
    ∀ b ∈ supp, b = (Sum.inl (baseCoset n) : Block n) := by
  have no_inf : ∀ f : ℕ → Block n, Function.Injective f → (∀ r, f r ∈ supp) → False :=
    fun f hinj hmem => by
      have hcard := Fintype.card_le_of_injective
        (fun i : Fin (supp.card + 1) => (⟨f i.1, hmem i.1⟩ : ↥supp))
        (fun i j h => Fin.ext (hinj (congrArg Subtype.val h)))
      simp at hcard
  have hnotP_vert : ∀ k : ℤ, (k < 0 ∨ (D.len : ℤ) < k) →
      (Sum.inl (D.vertAxis k) : Block n) ∉ D.pathBlocks := by
    intro k hk hmem
    rcases (mem_pathBlocks_inl D _).mp hmem with ⟨s, hs, heq⟩
    have := D.vertAxis_injective heq; omega
  have hnotP_edge : ∀ k : ℤ, (k < 0 ∨ (D.len : ℤ) ≤ k) →
      (Sum.inr (D.edgeAxis k) : Block n) ∉ D.pathBlocks := by
    intro k hk hmem
    rcases (mem_pathBlocks_inr D _).mp hmem with ⟨s, hs, heq⟩
    have := D.edgeAxis_injective heq; omega
  have hL : (0 : ℤ) < D.len := Int.natCast_pos.mpr D.len_pos
  have hpow_elem : ∀ {i j : ℕ}, i < j → (D.elem ^ j) * (D.elem⁻¹ ^ i) = D.elem ^ (j - i) :=
    fun {i j} hlt => by
      have hji : j - i + i = j := Nat.sub_add_cancel hlt.le
      conv_lhs => rw [← hji, pow_add, mul_assoc, inv_pow, mul_inv_cancel, mul_one]
  intro b hb
  cases b with
  | inl c =>
    by_cases hax : ∃ k : ℤ, D.vertAxis k = c
    · rcases hax with ⟨k, rfl⟩
      rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
      · exfalso
        refine no_inf (fun r => Sum.inl (D.vertAxis (k - r * D.len)))
          (fun i j h => by
            have := D.vertAxis_injective (Sum.inl.inj h)
            have : ((i : ℤ) - j) * D.len = 0 := by linarith
            have := (mul_eq_zero.mp this).resolve_right hL.ne'; omega) fun r => ?_
        induction r with
        | zero => simpa using hb
        | succ r ih =>
          have hnot := hnotP_vert (k - r * D.len) (Or.inl (by nlinarith))
          have hsm : D.elem⁻¹ • (Sum.inl (D.vertAxis (k - r * D.len)) : Block n) =
              Sum.inl (D.vertAxis (k - ↑(r + 1) * D.len)) := by
            refine inv_smul_eq_iff.mpr ?_
            change Sum.inl (D.vertAxis _) = Sum.inl (D.elem • D.vertAxis _)
            rw [D.elem_smul_vertAxis]; congr 2; push_cast; ring
          rw [← hsm]; exact (hinv _ hnot).mp ih
      · rw [D.vertAxis_zero]
      · exfalso
        refine no_inf (fun r => Sum.inl (D.vertAxis (k + r * D.len)))
          (fun i j h => by
            have := D.vertAxis_injective (Sum.inl.inj h)
            have : ((i : ℤ) - j) * D.len = 0 := by linarith
            have := (mul_eq_zero.mp this).resolve_right hL.ne'; omega) fun r => ?_
        induction r with
        | zero => simpa using hb
        | succ r ih =>
          have hnot := hnotP_vert (k + ↑(r + 1) * D.len) (Or.inr (by push_cast; nlinarith))
          have hsm : D.elem⁻¹ • (Sum.inl (D.vertAxis (k + ↑(r + 1) * D.len)) : Block n) =
              Sum.inl (D.vertAxis (k + r * D.len)) := by
            refine inv_smul_eq_iff.mpr ?_
            change Sum.inl (D.vertAxis _) = Sum.inl (D.elem • D.vertAxis _)
            rw [D.elem_smul_vertAxis]; congr 2; push_cast; ring
          exact (hinv _ hnot).mpr (hsm.symm ▸ ih)
    · exfalso
      have horb_not : ∀ r : ℕ, ((D.elem⁻¹ ^ r) • (Sum.inl c : Block n)) ∉ D.pathBlocks := by
        intro r hmem
        change (Sum.inl ((D.elem⁻¹ ^ r) • c) : Block n) ∈ D.pathBlocks at hmem
        rcases (mem_pathBlocks_inl D _).mp hmem with ⟨s, _, heq⟩
        have hpow_ax : ∀ m : ℕ, ∀ t : ℤ, (D.elem ^ m) • D.vertAxis t =
            D.vertAxis (t + m * D.len) := fun m => by
          induction m with
          | zero => intro t; simp
          | succ m ihm =>
            intro t; rw [pow_succ', mul_smul, ihm, D.elem_smul_vertAxis]
            congr 1; push_cast; ring
        apply hax ⟨s + r * D.len, ?_⟩
        rw [← hpow_ax r s, heq, ← mul_smul, inv_pow, mul_inv_cancel, one_smul]
      refine no_inf (fun r => (D.elem⁻¹ ^ r) • (Sum.inl c : Block n))
        (fun i j hij => ?_) (fun r => ?_)
      · suffices H : ∀ a b : ℕ, a < b →
            (D.elem⁻¹ ^ a) • (Sum.inl c : Block n) ≠ (D.elem⁻¹ ^ b) • (Sum.inl c : Block n) by
          rcases lt_trichotomy i j with h | h | h
          · exact absurd hij (H i j h)
          · exact h
          · exact absurd hij.symm (H j i h)
        intro a b hlt heq
        have h0 : (D.elem ^ b) • ((D.elem⁻¹ ^ a) • c) = (D.elem ^ b) • ((D.elem⁻¹ ^ b) • c) :=
          congrArg ((D.elem ^ b) • ·) (Sum.inl.inj heq)
        rw [← mul_smul, ← mul_smul, hpow_elem hlt, inv_pow, mul_inv_cancel, one_smul] at h0
        exact D.elem_no_coset_fix (Nat.sub_pos_of_lt hlt) c h0
      · induction r with
        | zero => rwa [pow_zero, one_smul]
        | succ r ih => rw [pow_succ', mul_smul]; exact (hinv _ (horb_not r)).mp ih
  | inr w =>
    exfalso
    by_cases hax : ∃ k : ℤ, D.edgeAxis k = w
    · rcases hax with ⟨k, rfl⟩
      by_cases hk : k < 0
      · refine no_inf (fun r => Sum.inr (D.edgeAxis (k - r * D.len)))
          (fun i j h => by
            have := D.edgeAxis_injective (Sum.inr.inj h)
            have : ((i : ℤ) - j) * D.len = 0 := by linarith
            have := (mul_eq_zero.mp this).resolve_right hL.ne'; omega) fun r => ?_
        induction r with
        | zero => simpa using hb
        | succ r ih =>
          have hnot := hnotP_edge (k - r * D.len) (Or.inl (by nlinarith))
          have hsm : D.elem⁻¹ • (Sum.inr (D.edgeAxis (k - r * D.len)) : Block n) =
              Sum.inr (D.edgeAxis (k - ↑(r + 1) * D.len)) := by
            refine inv_smul_eq_iff.mpr ?_
            change Sum.inr (D.edgeAxis _) = Sum.inr (D.elem * D.edgeAxis _)
            rw [D.elem_mul_edgeAxis]; congr 2; push_cast; ring
          rw [← hsm]; exact (hinv _ hnot).mp ih
      · refine no_inf (fun r => Sum.inr (D.edgeAxis (k + r * D.len)))
          (fun i j h => by
            have := D.edgeAxis_injective (Sum.inr.inj h)
            have : ((i : ℤ) - j) * D.len = 0 := by linarith
            have := (mul_eq_zero.mp this).resolve_right hL.ne'; omega) fun r => ?_
        induction r with
        | zero => simpa using hb
        | succ r ih =>
          have hnot := hnotP_edge (k + ↑(r + 1) * D.len) (Or.inr (by push_cast; nlinarith))
          have hsm : D.elem⁻¹ • (Sum.inr (D.edgeAxis (k + ↑(r + 1) * D.len)) : Block n) =
              Sum.inr (D.edgeAxis (k + r * D.len)) := by
            refine inv_smul_eq_iff.mpr ?_
            change Sum.inr (D.edgeAxis _) = Sum.inr (D.elem * D.edgeAxis _)
            rw [D.elem_mul_edgeAxis]; congr 2; push_cast; ring
          exact (hinv _ hnot).mpr (hsm.symm ▸ ih)
    · have horb_not : ∀ r : ℕ, ((D.elem⁻¹ ^ r) • (Sum.inr w : Block n)) ∉ D.pathBlocks := by
        intro r hmem
        change (Sum.inr ((D.elem⁻¹ ^ r) * w) : Block n) ∈ D.pathBlocks at hmem
        rcases (mem_pathBlocks_inr D _).mp hmem with ⟨s, _, heq⟩
        have hpow_ax : ∀ m : ℕ, ∀ t : ℤ, (D.elem ^ m) * D.edgeAxis t =
            D.edgeAxis (t + m * D.len) := fun m => by
          induction m with
          | zero => intro t; simp
          | succ m ihm =>
            intro t; rw [pow_succ', mul_assoc, ihm, D.elem_mul_edgeAxis]
            congr 1; push_cast; ring
        apply hax ⟨s + r * D.len, ?_⟩
        rw [← hpow_ax r s, heq, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
      have helem_ne : D.elem ≠ 1 := fun h1 =>
        D.elem_no_coset_fix Nat.one_pos (baseCoset n) (by simp [h1])
      refine no_inf (fun r => (D.elem⁻¹ ^ r) • (Sum.inr w : Block n))
        (fun i j hij => ?_) (fun r => ?_)
      · suffices H : ∀ a b : ℕ, a < b →
            (D.elem⁻¹ ^ a) • (Sum.inr w : Block n) ≠ (D.elem⁻¹ ^ b) • (Sum.inr w : Block n) by
          rcases lt_trichotomy i j with h | h | h
          · exact absurd hij (H i j h)
          · exact h
          · exact absurd hij.symm (H j i h)
        intro a b hlt heq
        have h0 : (D.elem ^ b) * ((D.elem⁻¹ ^ a) * w) = (D.elem ^ b) * ((D.elem⁻¹ ^ b) * w) :=
          congrArg ((D.elem ^ b) * ·) (Sum.inr.inj heq)
        rw [← mul_assoc, ← mul_assoc, hpow_elem hlt, inv_pow, mul_inv_cancel, one_mul] at h0
        exact freeGroup_pow_ne_one helem_ne (Nat.sub_pos_of_lt hlt)
          (mul_right_cancel (h0.trans (one_mul w).symm))
      · induction r with
        | zero => rwa [pow_zero, one_smul]
        | succ r ih => rw [pow_succ', mul_smul]; exact (hinv _ (horb_not r)).mp ih

end Mo509040Free

namespace Mo509040Glue

open OMA.S_mo_509040 Mo509040PartA Mo509040Field Mo509040Free

/-! ### Semilinear general linear group over `F : Subfield Kamb` -/

noncomputable def applyAut {F : Subfield Kamb} (σ : F ≃+* F) {x : Kamb} (hx : x ∈ F) : Kamb :=
  (σ ⟨x, hx⟩ : Kamb)

lemma applyAut_mem {F : Subfield Kamb} (σ : F ≃+* F) {x : Kamb} (hx : x ∈ F) :
    applyAut σ hx ∈ F := (σ ⟨x, hx⟩).2

lemma applyAut_zero {F : Subfield Kamb} (σ : F ≃+* F) :
    applyAut σ F.zero_mem = 0 := by
  change (σ 0 : Kamb) = 0; rw [map_zero]; rfl

lemma applyAut_one {F : Subfield Kamb} (σ : F ≃+* F) :
    applyAut σ F.one_mem = 1 := by
  change (σ 1 : Kamb) = 1; rw [map_one]; rfl

lemma applyAut_add {F : Subfield Kamb} (σ : F ≃+* F) {x y : Kamb} (hx : x ∈ F) (hy : y ∈ F) :
    applyAut σ (F.add_mem hx hy) = applyAut σ hx + applyAut σ hy := by
  change (σ (⟨x, hx⟩ + ⟨y, hy⟩) : Kamb) = _; rw [map_add]; rfl

lemma applyAut_mul {F : Subfield Kamb} (σ : F ≃+* F) {x y : Kamb} (hx : x ∈ F) (hy : y ∈ F) :
    applyAut σ (F.mul_mem hx hy) = applyAut σ hx * applyAut σ hy := by
  change (σ (⟨x, hx⟩ * ⟨y, hy⟩) : Kamb) = _; rw [map_mul]; rfl

lemma applyAut_eq_zero {F : Subfield Kamb} (σ : F ≃+* F) {x : Kamb} (hx : x ∈ F) :
    applyAut σ hx = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; exact applyAut_zero σ⟩
  exact congrArg Subtype.val (σ.injective (Subtype.ext (h.trans (applyAut_zero σ).symm)))

lemma applyAut_refl {F : Subfield Kamb} {x : Kamb} (hx : x ∈ F) :
    applyAut (1 : F ≃+* F) hx = x := rfl

lemma applyAut_mul_aut {F : Subfield Kamb} (σ₁ σ₂ : F ≃+* F) {x : Kamb} (hx : x ∈ F) :
    applyAut (σ₁ * σ₂) hx = applyAut σ₁ (applyAut_mem σ₂ hx) := rfl

lemma applyAut_inv_cancel {F : Subfield Kamb} (σ : F ≃+* F) {x : Kamb} (hx : x ∈ F) :
    applyAut σ⁻¹ (applyAut_mem σ hx) = x :=
  congrArg Subtype.val (σ.symm_apply_apply ⟨x, hx⟩)

lemma applyAut_cancel_inv {F : Subfield Kamb} (σ : F ≃+* F) {x : Kamb} (hx : x ∈ F) :
    applyAut σ (applyAut_mem σ⁻¹ hx) = x :=
  congrArg Subtype.val (σ.apply_symm_apply ⟨x, hx⟩)

lemma applyAut_sum_univ {F : Subfield Kamb} {ι : Type*} [Fintype ι] (σ : F ≃+* F)
    (f : ι → Kamb) (hf : ∀ i, f i ∈ F) :
    applyAut σ (F.sum_mem (t := Finset.univ) fun i _ => hf i) =
      ∑ i : ι, applyAut σ (hf i) := by
  change (σ ⟨∑ i : ι, f i, _⟩ : Kamb) = ∑ i : ι, (σ ⟨f i, hf i⟩ : Kamb)
  have heq : (⟨∑ i : ι, f i, F.sum_mem (t := Finset.univ) fun i _ => hf i⟩ : F) =
      ∑ i : ι, (⟨f i, hf i⟩ : F) :=
    Subtype.ext (AddSubmonoidClass.coe_finsetSum (fun i : ι => (⟨f i, hf i⟩ : F)) Finset.univ).symm
  rw [heq, map_sum, AddSubmonoidClass.coe_finsetSum]

noncomputable def liftMat {m : ℕ} (F : Subfield Kamb)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) Kamb) (hA : ∀ i j, A i j ∈ F) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  fun i j => ⟨A i j, hA i j⟩

lemma mapMatrix_liftMat {m : ℕ} (F : Subfield Kamb)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) Kamb) (hA : ∀ i j, A i j ∈ F) :
    F.subtype.mapMatrix (liftMat F A hA) = A := rfl

lemma det_liftMat {m : ℕ} (F : Subfield Kamb)
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) Kamb} (hA : ∀ i j, A i j ∈ F) :
    ((liftMat F A hA).det : Kamb) = A.det :=
  RingHom.map_det F.subtype (liftMat F A hA)

lemma inv_mem_subfield {m : ℕ} (F : Subfield Kamb)
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) Kamb} (hA : ∀ i j, A i j ∈ F)
    (hdet : A.det ≠ 0) : ∀ i j, A⁻¹ i j ∈ F := by
  let AF := liftMat F A hA
  have hdetF : AF.det ≠ 0 := fun h0 => hdet (by rw [← det_liftMat F hA, h0]; rfl)
  have hmul : A * F.subtype.mapMatrix AF⁻¹ = 1 := by
    change F.subtype.mapMatrix AF * F.subtype.mapMatrix AF⁻¹ = 1
    rw [← map_mul F.subtype.mapMatrix,
      Matrix.mul_nonsing_inv AF (isUnit_iff_ne_zero.mpr hdetF), map_one]
  have hinv_eq : A⁻¹ = F.subtype.mapMatrix AF⁻¹ := by
    calc A⁻¹ = A⁻¹ * (A * F.subtype.mapMatrix AF⁻¹) := by rw [hmul, mul_one]
      _ = (A⁻¹ * A) * F.subtype.mapMatrix AF⁻¹ := by rw [Matrix.mul_assoc]
      _ = F.subtype.mapMatrix AF⁻¹ := by
        rw [Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet), one_mul]
  intro i j; rw [hinv_eq]; exact (AF⁻¹ i j).2

noncomputable def mapMat {m : ℕ} {F : Subfield Kamb} (σ : F ≃+* F)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) Kamb) (hA : ∀ i j, A i j ∈ F) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) Kamb :=
  fun i j => applyAut σ (hA i j)

lemma mapMat_mem {m : ℕ} {F : Subfield Kamb} (σ : F ≃+* F)
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) Kamb} (hA : ∀ i j, A i j ∈ F) (i j : Fin (m + 1)) :
    mapMat σ A hA i j ∈ F :=
  applyAut_mem σ (hA i j)

lemma mapMat_eq_comp {m : ℕ} {F : Subfield Kamb} (σ : F ≃+* F)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) Kamb) (hA : ∀ i j, A i j ∈ F) :
    mapMat σ A hA = (F.subtype.comp σ.toRingHom).mapMatrix (liftMat F A hA) := rfl

lemma mapMat_det_ne {m : ℕ} {F : Subfield Kamb} (σ : F ≃+* F)
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) Kamb} (hA : ∀ i j, A i j ∈ F) (hd : A.det ≠ 0) :
    (mapMat σ A hA).det ≠ 0 := by
  have hdF : (liftMat F A hA).det ≠ 0 := fun h0 => hd (by rw [← det_liftMat F hA, h0]; rfl)
  rw [mapMat_eq_comp, ← RingHom.map_det]
  intro h0
  have h1 : σ (liftMat F A hA).det = 0 := Subtype.ext h0
  exact hdF (σ.injective (h1.trans (map_zero σ).symm))

lemma mapMat_one {m : ℕ} (F : Subfield Kamb) (σ : F ≃+* F)
    (h1 : ∀ i j : Fin (m + 1), (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) Kamb) i j ∈ F) :
    mapMat σ 1 h1 = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simpa [mapMat] using applyAut_one σ
  · simpa [mapMat, Matrix.one_apply_ne h] using applyAut_zero σ

lemma mapMat_mul {m : ℕ} {F : Subfield Kamb} (σ : F ≃+* F)
    {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) Kamb}
    (hA : ∀ i j, A i j ∈ F) (hB : ∀ i j, B i j ∈ F)
    (hAB : ∀ i j, (A * B) i j ∈ F) :
    mapMat σ (A * B) hAB = mapMat σ A hA * mapMat σ B hB := by
  have hlift : liftMat F (A * B) hAB = liftMat F A hA * liftMat F B hB := by
    ext i j; simp [liftMat, Matrix.mul_apply]
  rw [mapMat_eq_comp, hlift, map_mul (F.subtype.comp σ.toRingHom).mapMatrix,
    ← mapMat_eq_comp, ← mapMat_eq_comp]

lemma mul_mat_mem {m : ℕ} (F : Subfield Kamb)
    {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) Kamb}
    (hA : ∀ i j, A i j ∈ F) (hB : ∀ i j, B i j ∈ F) (i j : Fin (m + 1)) :
    (A * B) i j ∈ F := by
  rw [Matrix.mul_apply]
  exact F.sum_mem fun k _ => F.mul_mem (hA i k) (hB k j)

lemma one_mat_mem {m : ℕ} (F : Subfield Kamb) (i j : Fin (m + 1)) :
    (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) Kamb) i j ∈ F := by
  by_cases h : i = j
  · subst h; simp [F.one_mem]
  · simp [Matrix.one_apply_ne h, F.zero_mem]

structure SemiGL (m : ℕ) (F : Subfield Kamb) where
  σ : F ≃+* F
  A : Matrix (Fin (m + 1)) (Fin (m + 1)) Kamb
  hA : ∀ i j, A i j ∈ F
  det_ne : A.det ≠ 0

lemma SemiGL.ext {m : ℕ} {F : Subfield Kamb} {s₁ s₂ : SemiGL m F}
    (hσ : s₁.σ = s₂.σ) (hA : s₁.A = s₂.A) : s₁ = s₂ := by
  cases s₁; cases s₂; cases hσ; cases hA; rfl

noncomputable instance instGroupSemiGL (m : ℕ) (F : Subfield Kamb) : Group (SemiGL m F) where
  mul s₁ s₂ :=
    { σ := s₁.σ * s₂.σ
      A := s₁.A * mapMat s₁.σ s₂.A s₂.hA
      hA := mul_mat_mem F s₁.hA (mapMat_mem s₁.σ s₂.hA)
      det_ne := by
        rw [Matrix.det_mul]
        exact mul_ne_zero s₁.det_ne (mapMat_det_ne s₁.σ s₂.hA s₂.det_ne) }
  one :=
    { σ := 1
      A := 1
      hA := one_mat_mem F
      det_ne := by simp }
  inv s :=
    { σ := s.σ⁻¹
      A := mapMat s.σ⁻¹ s.A⁻¹ (inv_mem_subfield F s.hA s.det_ne)
      hA := mapMat_mem s.σ⁻¹ (inv_mem_subfield F s.hA s.det_ne)
      det_ne := mapMat_det_ne s.σ⁻¹ (inv_mem_subfield F s.hA s.det_ne)
        (by rw [Matrix.det_nonsing_inv, Ring.inverse_of_isUnit (isUnit_iff_ne_zero.mpr s.det_ne)]
            exact Units.ne_zero _) }
  mul_assoc s₁ s₂ s₃ := SemiGL.ext (mul_assoc _ _ _) (by
    change (s₁.A * mapMat s₁.σ s₂.A s₂.hA) * mapMat (s₁.σ * s₂.σ) s₃.A s₃.hA =
      s₁.A * mapMat s₁.σ (s₂.A * mapMat s₂.σ s₃.A s₃.hA) _
    rw [mapMat_mul s₁.σ s₂.hA (mapMat_mem s₂.σ s₃.hA), Matrix.mul_assoc]; rfl)
  one_mul s := SemiGL.ext (one_mul _) (one_mul s.A)
  mul_one s := SemiGL.ext (mul_one _) ((congrArg (s.A * ·) (mapMat_one F s.σ _)).trans (mul_one _))
  inv_mul_cancel s := SemiGL.ext (inv_mul_cancel _) (by
    change mapMat s.σ⁻¹ s.A⁻¹ _ * mapMat s.σ⁻¹ s.A s.hA = 1
    rw [← mapMat_mul s.σ⁻¹ (inv_mem_subfield F s.hA s.det_ne) s.hA
      (mul_mat_mem F (inv_mem_subfield F s.hA s.det_ne) s.hA)]
    have hinv : s.A⁻¹ * s.A = 1 :=
      Matrix.nonsing_inv_mul s.A (isUnit_iff_ne_zero.mpr s.det_ne)
    have h1 : mapMat s.σ⁻¹ (s.A⁻¹ * s.A)
        (mul_mat_mem F (inv_mem_subfield F s.hA s.det_ne) s.hA) =
        mapMat s.σ⁻¹ 1 (one_mat_mem F) := by
      ext i j
      exact congrArg (fun t => (s.σ⁻¹ t : Kamb)) (Subtype.ext (congrFun (congrFun hinv i) j))
    rw [h1, mapMat_one])

@[simp] lemma SemiGL.mul_σ {m : ℕ} {F : Subfield Kamb} (s₁ s₂ : SemiGL m F) :
    (s₁ * s₂).σ = s₁.σ * s₂.σ := rfl

@[simp] lemma SemiGL.one_σ {m : ℕ} {F : Subfield Kamb} :
    (1 : SemiGL m F).σ = 1 := rfl

@[simp] lemma SemiGL.inv_σ {m : ℕ} {F : Subfield Kamb} (s : SemiGL m F) :
    s⁻¹.σ = s.σ⁻¹ := rfl

noncomputable def semiVec {m : ℕ} {F : Subfield Kamb} (s : SemiGL m F)
    (z : Fin (m + 1) → Kamb) (hz : ∀ i, z i ∈ F) : Fin (m + 1) → Kamb :=
  s.A.mulVec (fun j => applyAut s.σ (hz j))

lemma semiVec_mem {m : ℕ} {F : Subfield Kamb} (s : SemiGL m F)
    {z : Fin (m + 1) → Kamb} (hz : ∀ i, z i ∈ F) (i : Fin (m + 1)) :
    semiVec s z hz i ∈ F := by
  simp only [semiVec, Matrix.mulVec, dotProduct]
  exact F.sum_mem fun j _ => F.mul_mem (s.hA i j) (applyAut_mem s.σ (hz j))

lemma semiVec_one {m : ℕ} {F : Subfield Kamb} {z : Fin (m + 1) → Kamb} (hz : ∀ i, z i ∈ F) :
    semiVec (1 : SemiGL m F) z hz = z :=
  Matrix.one_mulVec z

lemma semiVec_mul {m : ℕ} {F : Subfield Kamb} (s₁ s₂ : SemiGL m F)
    {z : Fin (m + 1) → Kamb} (hz : ∀ i, z i ∈ F) :
    semiVec (s₁ * s₂) z hz = semiVec s₁ (semiVec s₂ z hz) (semiVec_mem s₂ hz) := by
  ext i
  change ((s₁.A * mapMat s₁.σ s₂.A s₂.hA).mulVec (fun k => applyAut (s₁.σ * s₂.σ) (hz k))) i =
    (s₁.A.mulVec (fun j => applyAut s₁.σ (semiVec_mem s₂ hz j))) i
  rw [← Matrix.mulVec_mulVec]
  congr 1; ext j
  simp only [Matrix.mulVec, dotProduct, mapMat]
  have hsum := applyAut_sum_univ s₁.σ (fun k => s₂.A j k * applyAut s₂.σ (hz k))
    (fun k => F.mul_mem (s₂.hA j k) (applyAut_mem s₂.σ (hz k)))
  refine Eq.trans ?_ hsum.symm
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [applyAut_mul]; rfl

lemma semiVec_inv_apply {m : ℕ} {F : Subfield Kamb} (s : SemiGL m F)
    {z : Fin (m + 1) → Kamb} (hz : ∀ i, z i ∈ F) :
    semiVec s⁻¹ (semiVec s z hz) (semiVec_mem s hz) = z := by
  rw [← semiVec_mul, inv_mul_cancel, semiVec_one]

lemma semiVec_add {m : ℕ} {F : Subfield Kamb} (s : SemiGL m F)
    {z₁ z₂ : Fin (m + 1) → Kamb} (hz₁ : ∀ i, z₁ i ∈ F) (hz₂ : ∀ i, z₂ i ∈ F) :
    semiVec s (z₁ + z₂) (fun i => F.add_mem (hz₁ i) (hz₂ i)) =
      semiVec s z₁ hz₁ + semiVec s z₂ hz₂ := by
  have hfun : (fun j => applyAut s.σ (F.add_mem (hz₁ j) (hz₂ j))) =
      (fun j => applyAut s.σ (hz₁ j)) + (fun j => applyAut s.σ (hz₂ j)) :=
    funext fun j => applyAut_add s.σ (hz₁ j) (hz₂ j)
  simp only [semiVec, hfun, Matrix.mulVec_add]

lemma semiVec_smul {m : ℕ} {F : Subfield Kamb} (s : SemiGL m F)
    {c : Kamb} (hc : c ∈ F) {z : Fin (m + 1) → Kamb} (hz : ∀ i, z i ∈ F) :
    semiVec s (c • z) (fun i => F.mul_mem hc (hz i)) =
      applyAut s.σ hc • semiVec s z hz := by
  have hfun : (fun j => applyAut s.σ (F.mul_mem hc (hz j))) =
      applyAut s.σ hc • (fun j => applyAut s.σ (hz j)) :=
    funext fun j => applyAut_mul s.σ hc (hz j)
  simp only [semiVec, hfun, Matrix.mulVec_smul]

lemma semiVec_zero {m : ℕ} {F : Subfield Kamb} (s : SemiGL m F) :
    semiVec s (0 : Fin (m + 1) → Kamb) (fun _ => F.zero_mem) = 0 := by
  have hfun : (fun _ : Fin (m + 1) => applyAut s.σ F.zero_mem) = 0 :=
    funext fun _ => applyAut_zero s.σ
  simp only [semiVec, hfun, Matrix.mulVec_zero]

lemma semiVec_ne_zero {m : ℕ} {F : Subfield Kamb} (s : SemiGL m F)
    {z : Fin (m + 1) → Kamb} (hz : ∀ i, z i ∈ F) (hz0 : z ≠ 0) :
    semiVec s z hz ≠ 0 := fun h0 => hz0 (by
  have := semiVec_inv_apply s hz
  have heq : semiVec s⁻¹ (semiVec s z hz) (semiVec_mem s hz) =
      semiVec s⁻¹ 0 (fun _ => F.zero_mem) := by
    simp only [semiVec]; congr 1; ext j
    exact congrArg (fun t => (s.σ⁻¹ t : Kamb)) (Subtype.ext (congrFun h0 j))
  rw [heq, semiVec_zero] at this; exact this.symm)

/-! ### Projective equivalence in `Kamb^{m+1}` and normalized representatives -/

def projEq {m : ℕ} (v w : Fin (m + 1) → Kamb) : Prop :=
  ∃ c : Kamb, c ≠ 0 ∧ c • v = w

lemma projEq_refl {m : ℕ} (v : Fin (m + 1) → Kamb) : projEq v v :=
  ⟨1, one_ne_zero, one_smul _ _⟩

lemma projEq_symm {m : ℕ} {v w : Fin (m + 1) → Kamb} (h : projEq v w) : projEq w v := by
  rcases h with ⟨c, hc, rfl⟩
  exact ⟨c⁻¹, inv_ne_zero hc, inv_smul_smul₀ hc v⟩

lemma projEq_trans {m : ℕ} {u v w : Fin (m + 1) → Kamb}
    (h₁ : projEq u v) (h₂ : projEq v w) : projEq u w := by
  rcases h₁ with ⟨c₁, hc₁, rfl⟩; rcases h₂ with ⟨c₂, hc₂, rfl⟩
  exact ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, (mul_smul c₂ c₁ u).trans rfl⟩

lemma projEq_mem_scalar {m : ℕ} {F : Subfield Kamb} {v w : Fin (m + 1) → Kamb}
    (hv0 : v ≠ 0) (hv : ∀ i, v i ∈ F) (hw : ∀ i, w i ∈ F) (hp : projEq v w) :
    ∃ c : Kamb, c ≠ 0 ∧ c ∈ F ∧ c • v = w := by
  rcases hp with ⟨c, hc, hcw⟩
  have hex : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv0
  rcases hex with ⟨i, hi⟩
  refine ⟨c, hc, ?_, hcw⟩
  have hci : c = w i * (v i)⁻¹ := by
    have := congrFun hcw i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [← this, mul_inv_cancel_right₀ hi]
  rw [hci]; exact F.mul_mem (hw i) (F.inv_mem (hv i))

lemma semiVec_projEq {m : ℕ} {F : Subfield Kamb} (s : SemiGL m F)
    {v w : Fin (m + 1) → Kamb} (hv0 : v ≠ 0) (hv : ∀ i, v i ∈ F) (hw : ∀ i, w i ∈ F)
    (hp : projEq v w) : projEq (semiVec s v hv) (semiVec s w hw) := by
  obtain ⟨c, hc, hcF, rfl⟩ := projEq_mem_scalar hv0 hv hw hp
  exact ⟨applyAut s.σ hcF, fun h0 => hc ((applyAut_eq_zero s.σ hcF).mp h0),
    (semiVec_smul s hcF hv).symm⟩

lemma semiVec_fix_conj {m : ℕ} {F : Subfield Kamb} (s u : SemiGL m F)
    {z : Fin (m + 1) → Kamb} (hz0 : z ≠ 0) (hz : ∀ i, z i ∈ F)
    (hfix : projEq (semiVec u z hz) z) :
    projEq (semiVec (s * u * s⁻¹) (semiVec s z hz) (semiVec_mem s hz)) (semiVec s z hz) := by
  have heq : semiVec (s * u * s⁻¹) (semiVec s z hz) (semiVec_mem s hz) =
      semiVec s (semiVec u z hz) (semiVec_mem u hz) := by
    rw [← semiVec_mul, mul_assoc (s * u), inv_mul_cancel, mul_one, semiVec_mul]
  rw [heq]
  exact semiVec_projEq s (semiVec_ne_zero u hz hz0) (semiVec_mem u hz) hz hfix

noncomputable def normVec {m : ℕ} (z : Fin (m + 1) → Kamb) : Fin (m + 1) → Kamb := by
  classical
  exact if h : ∃ n : ℕ, ∃ hn : n < m + 1, z ⟨n, hn⟩ ≠ 0 then
    (z ⟨Nat.find h, (Nat.find_spec h).choose⟩)⁻¹ • z
  else 0

lemma normVec_spec {m : ℕ} {z : Fin (m + 1) → Kamb} (hz : z ≠ 0) :
    projEq z (normVec z) ∧ normVec z ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  have hex : ∃ n : ℕ, ∃ hn : n < m + 1, z ⟨n, hn⟩ ≠ 0 := ⟨i.1, i.2, hi⟩
  have hnz : z ⟨Nat.find hex, (Nat.find_spec hex).choose⟩ ≠ 0 := (Nat.find_spec hex).choose_spec
  have hnv : normVec z = (z ⟨Nat.find hex, (Nat.find_spec hex).choose⟩)⁻¹ • z := dif_pos hex
  rw [hnv]
  exact ⟨⟨_, inv_ne_zero hnz, rfl⟩, smul_ne_zero (inv_ne_zero hnz) hz⟩

lemma normVec_mem {m : ℕ} (F : Subfield Kamb) {z : Fin (m + 1) → Kamb} (hz : ∀ i, z i ∈ F)
    (i : Fin (m + 1)) : normVec z i ∈ F := by
  classical
  by_cases hex : ∃ n : ℕ, ∃ hn : n < m + 1, z ⟨n, hn⟩ ≠ 0
  · have hnv : normVec z = (z ⟨Nat.find hex, (Nat.find_spec hex).choose⟩)⁻¹ • z := dif_pos hex
    rw [hnv]; exact F.mul_mem (F.inv_mem (hz _)) (hz i)
  · have hnv : normVec z = 0 := dif_neg hex
    rw [hnv]; exact F.zero_mem

lemma normVec_eq_of_projEq {m : ℕ} {v w : Fin (m + 1) → Kamb} (hv : v ≠ 0)
    (hp : projEq v w) : normVec v = normVec w := by
  classical
  rcases hp with ⟨c, hc, rfl⟩
  have hiff : ∀ n, (∃ hn : n < m + 1, (c • v) ⟨n, hn⟩ ≠ 0) ↔
      (∃ hn : n < m + 1, v ⟨n, hn⟩ ≠ 0) :=
    fun n => ⟨fun ⟨hn, h⟩ => ⟨hn, right_ne_zero_of_mul h⟩,
      fun ⟨hn, h⟩ => ⟨hn, mul_ne_zero hc h⟩⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hexv : ∃ n, ∃ hn : n < m + 1, v ⟨n, hn⟩ ≠ 0 := ⟨i.1, i.2, hi⟩
  have hexw : ∃ n, ∃ hn : n < m + 1, (c • v) ⟨n, hn⟩ ≠ 0 := ⟨i.1, (hiff i.1).mpr ⟨i.2, hi⟩⟩
  have hfind : Nat.find hexw = Nat.find hexv :=
    le_antisymm (Nat.find_mono fun n => (hiff n).mpr) (Nat.find_mono fun n => (hiff n).mp)
  have hidx : (⟨Nat.find hexw, (Nat.find_spec hexw).choose⟩ : Fin (m + 1)) =
      ⟨Nat.find hexv, (Nat.find_spec hexv).choose⟩ := Fin.ext hfind
  have h1 : normVec v = (v ⟨Nat.find hexv, (Nat.find_spec hexv).choose⟩)⁻¹ • v := dif_pos hexv
  have h2 : normVec (c • v) =
      ((c • v) ⟨Nat.find hexw, (Nat.find_spec hexw).choose⟩)⁻¹ • (c • v) := dif_pos hexw
  rw [h1, h2, hidx]
  simp only [Pi.smul_apply, smul_eq_mul, mul_inv_rev, mul_smul, inv_smul_smul₀ hc]

/-! ### Extension compatibility `SemiExt` and homomorphism to `PGammaL` -/

def SemiExt {m : ℕ} {F₁ F₂ : Subfield Kamb} (hle : F₁ ≤ F₂)
    (s₁ : SemiGL m F₁) (s₂ : SemiGL m F₂) : Prop :=
  s₁.A = s₂.A ∧ ∀ {x : Kamb} (hx : x ∈ F₁), applyAut s₂.σ (hle hx) = applyAut s₁.σ hx

lemma SemiExt.one {m : ℕ} {F₁ F₂ : Subfield Kamb} (hle : F₁ ≤ F₂) :
    SemiExt hle (1 : SemiGL m F₁) (1 : SemiGL m F₂) :=
  ⟨rfl, fun _ => rfl⟩

lemma SemiExt.mul {m : ℕ} {F₁ F₂ : Subfield Kamb} {hle : F₁ ≤ F₂}
    {a₁ b₁ : SemiGL m F₁} {a₂ b₂ : SemiGL m F₂}
    (ha : SemiExt hle a₁ a₂) (hb : SemiExt hle b₁ b₂) :
    SemiExt hle (a₁ * b₁) (a₂ * b₂) := by
  refine ⟨?_, fun {x} hx => ?_⟩
  · change a₁.A * mapMat a₁.σ b₁.A b₁.hA = a₂.A * mapMat a₂.σ b₂.A b₂.hA
    have hmap : mapMat a₁.σ b₁.A b₁.hA = mapMat a₂.σ b₂.A b₂.hA := by
      ext i j
      have hb_ij : b₂.A i j = b₁.A i j := congrFun (congrFun hb.1.symm i) j
      have hsub : (⟨b₂.A i j, b₂.hA i j⟩ : F₂) = ⟨b₁.A i j, hle (b₁.hA i j)⟩ := Subtype.ext hb_ij
      exact (ha.2 (b₁.hA i j)).symm.trans (congrArg (fun t => (a₂.σ t : Kamb)) hsub.symm)
    rw [ha.1, hmap]
  · simp only [SemiGL.mul_σ, applyAut_mul_aut]
    have h1 := hb.2 hx
    have hsub : (⟨applyAut b₂.σ (hle hx), applyAut_mem b₂.σ (hle hx)⟩ : F₂) =
        ⟨applyAut b₁.σ hx, hle (applyAut_mem b₁.σ hx)⟩ := Subtype.ext h1
    exact (congrArg (fun t => (a₂.σ t : Kamb)) hsub).trans (ha.2 (applyAut_mem b₁.σ hx))

lemma SemiExt.inv {m : ℕ} {F₁ F₂ : Subfield Kamb} {hle : F₁ ≤ F₂}
    {s₁ : SemiGL m F₁} {s₂ : SemiGL m F₂} (hs : SemiExt hle s₁ s₂) :
    SemiExt hle s₁⁻¹ s₂⁻¹ := by
  have hinv_aut : ∀ {x : Kamb} (hx : x ∈ F₁), applyAut s₂.σ⁻¹ (hle hx) = applyAut s₁.σ⁻¹ hx := by
    intro x hx
    have hy := hs.2 (applyAut_mem s₁.σ⁻¹ hx)
    rw [applyAut_cancel_inv] at hy
    have hsub : (⟨x, hle hx⟩ : F₂) =
        ⟨applyAut s₂.σ (hle (applyAut_mem s₁.σ⁻¹ hx)), _⟩ := Subtype.ext hy.symm
    exact (congrArg (fun t => (s₂.σ⁻¹ t : Kamb)) hsub).trans (applyAut_inv_cancel s₂.σ _)
  refine ⟨?_, hinv_aut⟩
  change mapMat s₁.σ⁻¹ s₁.A⁻¹ _ = mapMat s₂.σ⁻¹ s₂.A⁻¹ _
  ext i j
  have h1 := (hinv_aut (inv_mem_subfield F₁ s₁.hA s₁.det_ne i j)).symm
  refine h1.trans (congrArg (fun t => (s₂.σ⁻¹ t : Kamb)) (Subtype.ext ?_))
  change s₁.A⁻¹ i j = s₂.A⁻¹ i j
  rw [hs.1]

lemma SemiExt.lift {m : ℕ} {α : Type*} {F₁ F₂ : Subfield Kamb} (hle : F₁ ≤ F₂)
    (g₁ : α → SemiGL m F₁) (g₂ : α → SemiGL m F₂)
    (hgen : ∀ a, SemiExt hle (g₁ a) (g₂ a)) (u : FreeGroup α) :
    SemiExt hle (FreeGroup.lift g₁ u) (FreeGroup.lift g₂ u) := by
  let H : Subgroup (FreeGroup α) :=
    { carrier := {u | SemiExt hle (FreeGroup.lift g₁ u) (FreeGroup.lift g₂ u)}
      one_mem' := by
        change SemiExt hle (FreeGroup.lift g₁ 1) _
        simp only [map_one]; exact SemiExt.one hle
      mul_mem' := fun {a b} ha hb => by
        change SemiExt hle (FreeGroup.lift g₁ (a * b)) _
        simp only [map_mul]; exact ha.mul hb
      inv_mem' := fun {a} ha => by
        change SemiExt hle (FreeGroup.lift g₁ a⁻¹) _
        simp only [map_inv]; exact ha.inv }
  have hle_top : (⊤ : Subgroup (FreeGroup α)) ≤ H := by
    rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨a, rfl⟩
    change SemiExt hle (FreeGroup.lift g₁ (FreeGroup.of a)) (FreeGroup.lift g₂ (FreeGroup.of a))
    rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    exact hgen a
  exact hle_top (Subgroup.mem_top (x := u))

lemma SemiExt.semiVec_eq {m : ℕ} {F₁ F₂ : Subfield Kamb} {hle : F₁ ≤ F₂}
    {s₁ : SemiGL m F₁} {s₂ : SemiGL m F₂} (hs : SemiExt hle s₁ s₂)
    {z : Fin (m + 1) → Kamb} (hz : ∀ i, z i ∈ F₁) :
    semiVec s₂ z (fun i => hle (hz i)) = semiVec s₁ z hz := by
  simp only [semiVec, hs.1]; congr 1; ext j; exact hs.2 (hz j)

noncomputable def semiAddEquiv {m : ℕ} {F : Subfield Kamb} (s : SemiGL m F) :
    (Fin (m + 1) → F) ≃+ (Fin (m + 1) → F) where
  toFun z i := ⟨semiVec s (fun j => (z j).1) (fun j => (z j).2) i,
    semiVec_mem s (fun j => (z j).2) i⟩
  invFun z i := ⟨semiVec s⁻¹ (fun j => (z j).1) (fun j => (z j).2) i,
    semiVec_mem s⁻¹ (fun j => (z j).2) i⟩
  left_inv z := funext fun i => Subtype.ext (congrFun (semiVec_inv_apply s (fun j => (z j).2)) i)
  right_inv z := funext fun i => Subtype.ext (by
    have := congrFun (semiVec_mul s s⁻¹ (fun j => (z j).2)) i
    rw [mul_inv_cancel, semiVec_one] at this; exact this.symm)
  map_add' z₁ z₂ := funext fun i => Subtype.ext
    (congrFun (semiVec_add s (fun j => (z₁ j).2) (fun j => (z₂ j).2)) i)

lemma semiAddEquiv_smul {m : ℕ} {F : Subfield Kamb} (s : SemiGL m F)
    (c : F) (z : Fin (m + 1) → F) :
    semiAddEquiv s (c • z) = s.σ c • semiAddEquiv s z :=
  funext fun i => Subtype.ext (congrFun (semiVec_smul s c.2 (fun j => (z j).2)) i)

noncomputable def semiPermFun {m : ℕ} {F : Subfield Kamb} (s : SemiGL m F) :
    PG m F → PG m F :=
  fun p => Projectivization.mk F (semiAddEquiv s p.rep)
    (fun h => p.rep_nonzero ((semiAddEquiv s).injective (h.trans (map_zero _).symm)))

lemma semiPermFun_mk {m : ℕ} {F : Subfield Kamb} (s : SemiGL m F)
    (z : Fin (m + 1) → F) (hz : z ≠ 0) :
    semiPermFun s (Projectivization.mk F z hz) =
      Projectivization.mk F (semiAddEquiv s z)
        (fun h => hz ((semiAddEquiv s).injective (h.trans (map_zero _).symm))) := by
  have hrep : Projectivization.mk F (Projectivization.mk F z hz).rep
      (Projectivization.mk F z hz).rep_nonzero = Projectivization.mk F z hz :=
    Projectivization.mk_rep _
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp hrep
  refine (Projectivization.mk_eq_mk_iff F _ _ _ _).mpr ⟨Units.map s.σ.toRingHom.toMonoidHom u, ?_⟩
  change s.σ (u : F) • semiAddEquiv s z = semiAddEquiv s (Projectivization.mk F z hz).rep
  rw [← semiAddEquiv_smul, ← hu]; rfl

noncomputable def semiToPGammaL {m : ℕ} (F : Subfield Kamb) :
    SemiGL m F →* PGammaL m F where
  toFun s :=
    ⟨{ toFun := semiPermFun s
       invFun := semiPermFun s⁻¹
       left_inv := fun p => by
         rw [← Projectivization.mk_rep p, semiPermFun_mk, semiPermFun_mk]
         exact (Projectivization.mk_eq_mk_iff F _ _ _ _).mpr
           ⟨1, (one_smul F p.rep).trans ((semiAddEquiv s).left_inv p.rep).symm⟩
       right_inv := fun p => by
         rw [← Projectivization.mk_rep p, semiPermFun_mk, semiPermFun_mk]
         exact (Projectivization.mk_eq_mk_iff F _ _ _ _).mpr
           ⟨1, (one_smul F p.rep).trans ((semiAddEquiv s).right_inv p.rep).symm⟩ },
     ⟨s.σ, semiAddEquiv s, semiAddEquiv_smul s, semiPermFun_mk s⟩⟩
  map_one' := Subtype.ext (Equiv.ext fun p => by
    rw [← Projectivization.mk_rep p]
    change semiPermFun 1 _ = _
    rw [semiPermFun_mk]
    refine (Projectivization.mk_eq_mk_iff F _ _ _ _).mpr ⟨1, (one_smul F p.rep).trans ?_⟩
    ext i; exact (congrFun (semiVec_one (fun j => (p.rep j).2)) i).symm)
  map_mul' s₁ s₂ := Subtype.ext (Equiv.ext fun p => by
    rw [← Projectivization.mk_rep p]
    change semiPermFun (s₁ * s₂) _ = semiPermFun s₁ (semiPermFun s₂ _)
    rw [semiPermFun_mk, semiPermFun_mk, semiPermFun_mk]
    refine (Projectivization.mk_eq_mk_iff F _ _ _ _).mpr ⟨1, (one_smul F _).trans ?_⟩
    ext i; exact (congrFun (semiVec_mul s₁ s₂ (fun j => (p.rep j).2)) i).symm)

lemma semiToPGammaL_eq_iff {m : ℕ} {F : Subfield Kamb} (s : SemiGL m F)
    (v w : Fin (m + 1) → F) (hv : v ≠ 0) (hw : w ≠ 0) :
    (semiToPGammaL F s) • Projectivization.mk F v hv = Projectivization.mk F w hw ↔
      projEq (semiVec s (fun j => (v j).1) (fun j => (v j).2)) (fun j => (w j).1) := by
  change semiPermFun s (Projectivization.mk F v hv) = Projectivization.mk F w hw ↔ _
  rw [semiPermFun_mk, Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨u, hu⟩
    have hu0 : (u.1 : Kamb) ≠ 0 := fun h0 => u.ne_zero (Subtype.ext h0)
    refine ⟨(u.1 : Kamb)⁻¹, inv_ne_zero hu0, ?_⟩
    ext i
    have hi : (u.1 : Kamb) * (w i).1 = semiVec s (fun j => (v j).1) (fun j => (v j).2) i :=
      congrArg Subtype.val (congrFun hu i)
    simp only [Pi.smul_apply, smul_eq_mul, ← hi, inv_mul_cancel_left₀ hu0]
  · intro hp
    have hv0 : (fun j => (v j).1) ≠ 0 := fun h0 => hv (funext fun j => Subtype.ext (congrFun h0 j))
    obtain ⟨c, hc, hcF, hcw⟩ := projEq_mem_scalar
      (semiVec_ne_zero s (fun j => (v j).2) hv0)
      (semiVec_mem s (fun j => (v j).2)) (fun j => (w j).2) hp
    have hcF0 : (⟨c, hcF⟩ : F) ≠ 0 := fun h0 => hc (congrArg Subtype.val h0)
    refine ⟨(Units.mk0 ⟨c, hcF⟩ hcF0)⁻¹, ?_⟩
    ext i
    have hi : c * semiVec s (fun j => (v j).1) (fun j => (v j).2) i = (w i).1 := congrFun hcw i
    change c⁻¹ * (w i).1 = semiVec s (fun j => (v j).1) (fun j => (v j).2) i
    rw [← hi, inv_mul_cancel_left₀ hc]

/-! ### Basepoint `e0`, stage structure, and initial stage -/

noncomputable def e0Vec (m : ℕ) : Fin (m + 1) → Kamb :=
  fun i => if i = 0 then 1 else 0

lemma e0Vec_ne_zero (m : ℕ) : e0Vec m ≠ 0 := fun h =>
  (one_ne_zero (α := Kamb)) (by simpa [e0Vec] using congrFun h 0)

lemma e0Vec_mem (m : ℕ) (F : Subfield Kamb) (i : Fin (m + 1)) : e0Vec m i ∈ F := by
  by_cases hi : i = 0
  · simp [e0Vec, hi, F.one_mem]
  · simp [e0Vec, hi, F.zero_mem]

lemma k0_mem_LSub (S : Set Var) (c : k0) : k0ToK c ∈ LSub S :=
  ESub_le_LSub S (k0ToK_mem_ESub S c)

lemma xK_mem_LSub {S : Set Var} {p : Var} (hp : p ∈ S) : xK p ∈ LSub S :=
  ESub_le_LSub S (xK_mem_ESub hp)

lemma lift_aut_k0_xK {m : ℕ} {α : Type*} {S : Set Var}
    (perm : FreeGroup α →* Equiv.Perm S) (gen : α → SemiGL m (LSub S))
    (hk0 : ∀ (a : α) (c : k0), applyAut (gen a).σ (k0_mem_LSub S c) = k0ToK c)
    (hxK : ∀ (a : α) (x : S),
      applyAut (gen a).σ (xK_mem_LSub x.2) = xK (perm (FreeGroup.of a) x).1)
    (u : FreeGroup α) :
    (∀ c : k0, applyAut (FreeGroup.lift gen u).σ (k0_mem_LSub S c) = k0ToK c) ∧
    (∀ x : S, applyAut (FreeGroup.lift gen u).σ (xK_mem_LSub x.2) = xK (perm u x).1) := by
  set ρ := FreeGroup.lift gen
  let H : Subgroup (FreeGroup α) :=
    { carrier := {u |
        (∀ c : k0, applyAut (ρ u).σ (k0_mem_LSub S c) = k0ToK c) ∧
        (∀ x : S, applyAut (ρ u).σ (xK_mem_LSub x.2) = xK (perm u x).1)}
      one_mem' := ⟨fun c => by simp only [map_one, SemiGL.one_σ, applyAut_refl],
        fun x => by simp only [map_one, SemiGL.one_σ, applyAut_refl, Equiv.Perm.coe_one, id_eq]⟩
      mul_mem' := fun {u₁ u₂} h₁ h₂ => ⟨fun c => by
          simp only [map_mul, SemiGL.mul_σ, applyAut_mul_aut]
          have hsub : (⟨applyAut (ρ u₂).σ _, _⟩ : LSub S) =
              ⟨k0ToK c, k0_mem_LSub S c⟩ := Subtype.ext (h₂.1 c)
          exact (congrArg (fun t => ((ρ u₁).σ t : Kamb)) hsub).trans (h₁.1 c),
        fun x => by
          simp only [map_mul, SemiGL.mul_σ, applyAut_mul_aut, Equiv.Perm.coe_mul,
            Function.comp_apply]
          have hsub : (⟨applyAut (ρ u₂).σ (xK_mem_LSub x.2),
                applyAut_mem (ρ u₂).σ (xK_mem_LSub x.2)⟩ : LSub S) =
              ⟨xK (perm u₂ x).1, xK_mem_LSub (perm u₂ x).2⟩ := Subtype.ext (h₂.2 x)
          exact (congrArg (fun t => ((ρ u₁).σ t : Kamb)) hsub).trans (h₁.2 (perm u₂ x))⟩
      inv_mem' := fun {u} h => ⟨fun c => by
          simp only [map_inv, SemiGL.inv_σ]
          have hsub : (⟨k0ToK c, k0_mem_LSub S c⟩ : LSub S) =
              ⟨applyAut (ρ u).σ (k0_mem_LSub S c), _⟩ := Subtype.ext (h.1 c).symm
          exact (congrArg (fun t => ((ρ u).σ⁻¹ t : Kamb)) hsub).trans
            (applyAut_inv_cancel (ρ u).σ _),
        fun x => by
          simp only [map_inv, SemiGL.inv_σ]
          let y := (perm u).symm x
          have hyx : perm u y = x := (perm u).apply_symm_apply x
          have hsub : (⟨xK x.1, xK_mem_LSub x.2⟩ : LSub S) =
              ⟨applyAut (ρ u).σ (xK_mem_LSub y.2), _⟩ :=
            Subtype.ext ((congrArg (fun z : S => xK z.1) hyx.symm).trans (h.2 y).symm)
          exact (congrArg (fun t => ((ρ u).σ⁻¹ t : Kamb)) hsub).trans
            (applyAut_inv_cancel (ρ u).σ _)⟩ }
  have htop : (⊤ : Subgroup (FreeGroup α)) ≤ H := by
    rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨a, rfl⟩
    exact ⟨fun c => by simpa only [ρ, FreeGroup.lift_apply_of] using hk0 a c,
      fun x => by simpa only [ρ, FreeGroup.lift_apply_of] using hxK a x⟩
  exact htop (Subgroup.mem_top (x := u))

structure Stage (m r : ℕ) where
  t : ℕ
  X : Set Var
  hX_sub : X ⊆ {p : Var | p.1 < t}
  hX_cnt : X.Countable
  perm : FG r →* Equiv.Perm X
  gen : Fin r → SemiGL m (LSub X)
  gen_k0 : ∀ (i : Fin r) (c : k0), applyAut (gen i).σ (k0_mem_LSub X c) = k0ToK c
  gen_xK : ∀ (i : Fin r) (x : X),
    applyAut (gen i).σ (xK_mem_LSub x.2) = xK (perm (FreeGroup.of i) x).1
  free : ∀ (u : FG r), u ≠ 1 → ∀ (z : Fin (m + 1) → Kamb) (hz : ∀ i, z i ∈ LSub X),
    z ≠ 0 → ¬ projEq (semiVec (FreeGroup.lift gen u) z hz) z

noncomputable def Stage.ρ {m r : ℕ} (st : Stage m r) : FG r →* SemiGL m (LSub st.X) :=
  FreeGroup.lift st.gen

lemma Stage.ρ_k0_xK {m r : ℕ} (st : Stage m r) (u : FG r) :
    (∀ c : k0, applyAut (st.ρ u).σ (k0_mem_LSub st.X c) = k0ToK c) ∧
    (∀ x : st.X, applyAut (st.ρ u).σ (xK_mem_LSub x.2) = xK (st.perm u x).1) :=
  lift_aut_k0_xK st.perm st.gen st.gen_k0 st.gen_xK u

noncomputable def stage0 (m : ℕ) : Stage m 0 where
  t := 0
  X := ∅
  hX_sub := Set.empty_subset _
  hX_cnt := Set.countable_empty
  perm := FreeGroup.lift Fin.elim0
  gen := Fin.elim0
  gen_k0 i := Fin.elim0 i
  gen_xK i := Fin.elim0 i
  free u hu := absurd (FreeGroup.toWord_eq_nil_iff.mp (by
    rcases hw : u.toWord with _ | ⟨⟨i, _⟩, _⟩
    · rfl
    · exact Fin.elim0 i)) hu

def StageStep {m r : ℕ} (st : Stage m r) (st' : Stage m (r + 1)) : Prop :=
  ∃ hsub : st.X ⊆ st'.X, ∀ i : Fin r, SemiExt (LSub_mono hsub) (st.gen i) (st'.gen i.castSucc)

/-! ### Finite block support in `LSub (⋃ b, blockSet b)` -/

section BlockSupport

variable {r : ℕ} (B : Block r → Set Var)

noncomputable def LBlock (F : Finset (Block r)) : Subfield Kamb :=
  LSub (⋃ b ∈ F, B b)

lemma LBlock_mono {F₁ F₂ : Finset (Block r)} (h : F₁ ⊆ F₂) :
    LBlock B F₁ ≤ LBlock B F₂ :=
  LSub_mono fun _ hp => by
    simp only [Set.mem_iUnion] at hp ⊢
    rcases hp with ⟨b, hb, hpb⟩
    exact ⟨b, h hb, hpb⟩

lemma LBlock_inter [DecidableEq (CosetFG r)]
    (hdisj : ∀ b₁ b₂, b₁ ≠ b₂ → Disjoint (B b₁) (B b₂))
    (F₁ F₂ : Finset (Block r)) :
    LBlock B (F₁ ∩ F₂) = LBlock B F₁ ⊓ LBlock B F₂ := by
  rw [LBlock, LBlock, LBlock, ← LSub_inter]
  congr 1; ext p
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_inter]
  constructor
  · rintro ⟨b, ⟨h₁, h₂⟩, hp⟩; exact ⟨⟨b, h₁, hp⟩, ⟨b, h₂, hp⟩⟩
  · rintro ⟨⟨b₁, h₁, hp₁⟩, ⟨b₂, h₂, hp₂⟩⟩
    by_cases heq : b₁ = b₂
    · subst heq; exact ⟨b₁, ⟨h₁, h₂⟩, hp₁⟩
    · exact absurd ⟨hp₁,
      hp₂⟩ (Set.disjoint_left.mp (hdisj b₁ b₂ heq) hp₁ |> fun h => h ∘ And.right)

lemma exists_finset_LBlock [DecidableEq (CosetFG r)] {m : ℕ} {X' : Set Var}
    (hcov : X' ⊆ ⋃ b, B b) {w : Fin (m + 1) → Kamb} (hw : ∀ i, w i ∈ LSub X') :
    ∃ F : Finset (Block r), ∀ i, w i ∈ LBlock B F := by
  have hi : ∀ i : Fin (m + 1), ∃ F : Finset (Block r), w i ∈ LBlock B F := fun i => by
    obtain ⟨S, hSX', hwi⟩ := LSub_exists_finset (hw i)
    have hpb : ∀ p : S, ∃ b : Block r, p.1 ∈ B b := fun p =>
      Set.mem_iUnion.mp (hcov (hSX' p.2))
    choose fb hfb using hpb
    refine ⟨Finset.univ.image fb, LSub_mono (fun p hp => ?_) hwi⟩
    exact Set.mem_iUnion₂.mpr ⟨fb ⟨p, hp⟩, Finset.mem_image_of_mem fb (Finset.mem_univ _),
      hfb ⟨p, hp⟩⟩
  choose Fi hFi using hi
  exact ⟨Finset.univ.biUnion Fi, fun i =>
    LBlock_mono B (Finset.subset_biUnion_of_mem Fi (Finset.mem_univ i)) (hFi i)⟩

lemma exists_min_LBlock [DecidableEq (CosetFG r)] {m : ℕ} {X' : Set Var}
    (hcov : X' ⊆ ⋃ b, B b) (hdisj : ∀ b₁ b₂, b₁ ≠ b₂ → Disjoint (B b₁) (B b₂))
    {w : Fin (m + 1) → Kamb} (hw : ∀ i, w i ∈ LSub X') :
    ∃ supp : Finset (Block r),
      ∀ F : Finset (Block r), (∀ i, w i ∈ LBlock B F) ↔ supp ⊆ F := by
  classical
  obtain ⟨F₀, hF₀⟩ := exists_finset_LBlock B hcov hw
  let supp : Finset (Block r) := F₀.filter (fun b => ¬ ∀ i, w i ∈ LBlock B (F₀.erase b))
  have hmem_of_inter : ∀ E : Finset (Block r), E ⊆ F₀ → (∀ b ∈ F₀ \ E, b ∉ supp) →
      ∀ i, w i ∈ LBlock B E := by
    intro E hEF₀ hdiff
    have hrec : ∀ k (E : Finset (Block r)), (F₀ \ E).card = k → E ⊆ F₀ →
        (∀ b ∈ F₀ \ E, b ∉ supp) → ∀ i, w i ∈ LBlock B E := by
      intro k
      induction k with
      | zero =>
        intro E hcard hsub _
        have hF₀E : F₀ ⊆ E := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
        exact fun i => LBlock_mono B hF₀E (hF₀ i)
      | succ k ih =>
        intro E hcard hsub hd
        have hpos : 0 < (F₀ \ E).card := by omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
        have hbF₀ : b ∈ F₀ := (Finset.mem_sdiff.mp hb).1
        have hbE : b ∉ E := (Finset.mem_sdiff.mp hb).2
        have hns : b ∉ supp := hd b hb
        have hwb : ∀ i, w i ∈ LBlock B (F₀.erase b) := by
          by_contra hnot; exact hns (Finset.mem_filter.mpr ⟨hbF₀, hnot⟩)
        let E' := insert b E
        have hsd : F₀ \ E' = (F₀ \ E).erase b := by
          ext x; simp only [E', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
        have hcard' : (F₀ \ E').card = k := by
          rw [hsd, Finset.card_erase_of_mem hb]; omega
        have hwE' := ih E' hcard' (Finset.insert_subset_iff.mpr ⟨hbF₀, hsub⟩)
          (fun x hx => hd x (Finset.mem_of_mem_erase (hsd ▸ hx)))
        have hint : E' ∩ F₀.erase b = E := by
          ext x; simp only [E', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | hxE, hne, _⟩
            · exact absurd rfl hne
            · exact hxE
          · intro hxE
            exact ⟨Or.inr hxE, fun hxb => hbE (hxb ▸ hxE), hsub hxE⟩
        intro i
        rw [← hint, LBlock_inter B hdisj]
        exact ⟨hwE' i, hwb i⟩
    exact hrec (F₀ \ E).card E rfl hEF₀ hdiff
  have hsupp_mem : ∀ i, w i ∈ LBlock B supp :=
    hmem_of_inter supp (Finset.filter_subset _ F₀) fun _ hb => (Finset.mem_sdiff.mp hb).2
  refine ⟨supp, fun F => ⟨fun hF b hbs => ?_, fun hsub i => LBlock_mono B hsub (hsupp_mem i)⟩⟩
  by_contra hbF
  have hbs' := Finset.mem_filter.mp hbs
  apply hbs'.2; intro i
  have hsub : F₀ ∩ F ⊆ F₀.erase b := fun x hx =>
    Finset.mem_erase.mpr ⟨fun hxb => hbF (hxb ▸ (Finset.mem_inter.mp hx).2),
      (Finset.mem_inter.mp hx).1⟩
  refine LBlock_mono B hsub ?_
  rw [LBlock_inter B hdisj]; exact ⟨hF₀ i, hF i⟩

end BlockSupport

/-! ### Countability of `FG r` and `CosetFG r` -/

instance instCountableFG (r : ℕ) : Countable (FG r) :=
  Function.Surjective.countable (f := FreeGroup.mk) fun u => ⟨u.toWord, FreeGroup.mk_toWord⟩

instance instCountableCosetFG (r : ℕ) : Countable (CosetFG r) :=
  Function.Surjective.countable (QuotientGroup.mk_surjective)

/-! ### One-step Bass-Serre extension `extendStage` -/

lemma extendStage {m r : ℕ} (hm : 0 < m) (st : Stage m r)
    (v : Fin (m + 1) → Kamb) (hv0 : v ≠ 0) (hvX : ∀ i, v i ∈ LSub st.X)
    (hnotOrb : ∀ u : FG r, ¬ projEq (semiVec (st.ρ u) (e0Vec m) (e0Vec_mem m _)) v) :
    ∃ st' : Stage m (r + 1),
      StageStep st st' ∧
      projEq (semiVec (st'.ρ (FreeGroup.of (Fin.last r))) (e0Vec m) (e0Vec_mem m _)) v := by
  classical
  have : Countable st.X := st.hX_cnt.to_subtype
  let NewIdx : Type :=
    ({c : CosetFG r // c ≠ baseCoset r} × st.X) ⊕ (FG (r + 1) × (Fin (m + 1) × Fin m))
  obtain ⟨enc, henc⟩ := exists_injective_nat NewIdx
  let newVar : NewIdx → Var := fun idx => (st.t, enc idx)
  have hnewVar_inj : Function.Injective newVar := fun a b h =>
    henc (congrArg Prod.snd h)
  let Z : Set Var := Set.range newVar
  let X' : Set Var := st.X ∪ Z
  have hdisj : Disjoint st.X Z := Set.disjoint_left.mpr fun p hpX ⟨idx, hidx⟩ => by
    have hlt : p.1 < st.t := st.hX_sub hpX
    have heq : p.1 = st.t := congrArg Prod.fst hidx.symm
    omega
  have hX'_sub : X' ⊆ {p : Var | p.1 < st.t + 1} := by
    rintro p (hpX | ⟨idx, rfl⟩)
    · exact Nat.lt_succ_of_lt (st.hX_sub hpX)
    · exact Nat.lt_succ_self st.t
  have hX'_cnt : X'.Countable := st.hX_cnt.union (Set.countable_range newVar)
  let Model : Type := (CosetFG r × st.X) ⊕ (FG (r + 1) × (Fin (m + 1) × Fin m))
  let modelSmul (u : FG (r + 1)) : Model → Model
    | Sum.inl (c, x) => Sum.inl (u • c, st.perm (cosetCocycle u c) x)
    | Sum.inr (w, q) => Sum.inr (u * w, q)
  have hms_one : ∀ a : Model, modelSmul 1 a = a := by
    rintro (⟨c, x⟩ | ⟨w, q⟩)
    · change Sum.inl (1 • c, st.perm (cosetCocycle 1 c) x) = Sum.inl (c, x)
      rw [one_smul, cosetCocycle_one, map_one]; rfl
    · simp [modelSmul]
  have hms_mul : ∀ u₁ u₂ (a : Model), modelSmul (u₁ * u₂) a = modelSmul u₁ (modelSmul u₂ a) := by
    intro u₁ u₂; rintro (⟨c, x⟩ | ⟨w, q⟩)
    · simp only [modelSmul, mul_smul, cosetCocycle_mul, map_mul, Equiv.Perm.coe_mul,
        Function.comp_apply]
    · simp only [modelSmul, mul_assoc]
  let modelPerm : FG (r + 1) →* Equiv.Perm Model :=
    { toFun := fun u =>
        { toFun := modelSmul u
          invFun := modelSmul u⁻¹
          left_inv := fun a => by rw [← hms_mul, inv_mul_cancel, hms_one]
          right_inv := fun a => by rw [← hms_mul, mul_inv_cancel, hms_one] }
      map_one' := Equiv.ext hms_one
      map_mul' := fun u₁ u₂ => Equiv.ext (hms_mul u₁ u₂) }
  let toX' : Model → X'
    | Sum.inl (c, x) =>
      if hc : c = baseCoset r then ⟨x.1, Or.inl x.2⟩
      else ⟨newVar (Sum.inl (⟨c, hc⟩, x)), Or.inr ⟨_, rfl⟩⟩
    | Sum.inr (w, q) => ⟨newVar (Sum.inr (w, q)), Or.inr ⟨_, rfl⟩⟩
  have hnot_old_new : ∀ (x : st.X) (idx : NewIdx), x.1 ≠ newVar idx := fun x idx h =>
    Set.disjoint_left.mp hdisj x.2 ⟨idx, h.symm⟩
  have htoX'_bij : Function.Bijective toX' := by
    refine ⟨?_, ?_⟩
    · intro a₁ a₂ h
      have hv := congrArg Subtype.val h
      rcases a₁ with ⟨c₁, x₁⟩ | ⟨w₁, q₁⟩ <;> rcases a₂ with ⟨c₂, x₂⟩ | ⟨w₂, q₂⟩
      · by_cases h₁ : c₁ = baseCoset r <;> by_cases h₂ : c₂ = baseCoset r <;>
          simp only [toX', dif_pos, dif_neg, h₁, h₂, not_false_eq_true] at hv
        · subst h₁; subst h₂; exact congrArg Sum.inl (Prod.ext rfl (Subtype.ext hv))
        · exact absurd hv (hnot_old_new x₁ _)
        · exact absurd hv.symm (hnot_old_new x₂ _)
        · rcases Prod.mk.inj (Sum.inl.inj (hnewVar_inj hv)) with ⟨hcc, hxx⟩
          exact congrArg Sum.inl (Prod.ext (congrArg Subtype.val hcc) hxx)
      · by_cases h₁ : c₁ = baseCoset r <;>
          simp only [toX', dif_pos, dif_neg, h₁, not_false_eq_true] at hv
        · exact absurd hv (hnot_old_new x₁ _)
        · exact nomatch hnewVar_inj hv
      · by_cases h₂ : c₂ = baseCoset r <;>
          simp only [toX', dif_pos, dif_neg, h₂, not_false_eq_true] at hv
        · exact absurd hv.symm (hnot_old_new x₂ _)
        · exact nomatch hnewVar_inj hv
      · exact congrArg Sum.inr (Sum.inr.inj (hnewVar_inj hv))
    · rintro ⟨p, hpX | ⟨⟨⟨⟨c, hc⟩, x⟩⟩ | ⟨w, q⟩, rfl⟩⟩
      · refine ⟨Sum.inl (baseCoset r, ⟨p, hpX⟩), ?_⟩; simp [toX']
      · refine ⟨Sum.inl (c, x), ?_⟩; simp [toX', hc]
      · exact ⟨Sum.inr (w, q), rfl⟩
  let eModel : Model ≃ X' := Equiv.ofBijective toX' htoX'_bij
  have heModel_apply : ∀ a : Model, eModel a = toX' a := fun _ => rfl
  let perm' : FG (r + 1) →* Equiv.Perm X' :=
    { toFun := fun u => eModel.symm.trans ((modelPerm u).trans eModel)
      map_one' := Equiv.ext fun x => by simp [map_one]
      map_mul' := fun u₁ u₂ => Equiv.ext fun x => by
        simp [map_mul, Equiv.trans_apply] }
  have hperm'_apply : ∀ u (a : Model), perm' u (eModel a) = eModel (modelSmul u a) := fun u a => by
    change eModel (modelSmul u (eModel.symm (eModel a))) = _
    rw [eModel.symm_apply_apply]
  have hperm'_old : ∀ (g : FG r) (x : st.X),
      (perm' (inlFG g) ⟨x.1, Or.inl x.2⟩).1 = (st.perm g x).1 := fun g x => by
    have hx : (⟨x.1, Or.inl x.2⟩ : X') = eModel (Sum.inl (baseCoset r, x)) := by
      simp [heModel_apply, toX']
    have hfix : inlFG g • baseCoset r = baseCoset r :=
      smul_baseCoset_eq_baseCoset_iff.mpr ⟨g, rfl⟩
    rw [hx, hperm'_apply, heModel_apply]
    simp [modelSmul, toX', hfix, cosetCocycle_inlFG_base]
  have hperm'_Z_mem : ∀ (g : FG r) (z : Z),
      (perm' (inlFG g) ⟨z.1, Or.inr z.2⟩).1 ∈ Z := fun g z => by
    rcases z with ⟨_, ⟨⟨⟨c, hc⟩, x⟩ | ⟨w, q⟩, rfl⟩⟩
    · have hz : (⟨newVar (Sum.inl (⟨c, hc⟩, x)), Or.inr ⟨_, rfl⟩⟩ : X') =
          eModel (Sum.inl (c, x)) := by simp [heModel_apply, toX', hc]
      have hc' : inlFG g • c ≠ baseCoset r := fun heq => hc (by
        have := congrArg ((inlFG g)⁻¹ • ·) heq
        rw [inv_smul_smul, ← map_inv,
          smul_baseCoset_eq_baseCoset_iff.mpr ⟨g⁻¹, rfl⟩] at this
        exact this)
      rw [hz, hperm'_apply, heModel_apply]
      simp only [modelSmul, toX', dif_neg hc']
      exact ⟨_, rfl⟩
    · have hz : (⟨newVar (Sum.inr (w, q)), Or.inr ⟨_, rfl⟩⟩ : X') =
          eModel (Sum.inr (w, q)) := rfl
      rw [hz, hperm'_apply, heModel_apply]
      exact ⟨_, rfl⟩
  let eZ (g : FG r) : Z ≃ Z :=
    { toFun := fun z => ⟨(perm' (inlFG g) ⟨z.1, Or.inr z.2⟩).1, hperm'_Z_mem g z⟩
      invFun := fun z => ⟨(perm' (inlFG g⁻¹) ⟨z.1, Or.inr z.2⟩).1, hperm'_Z_mem g⁻¹ z⟩
      left_inv := fun z => Subtype.ext (by
        have hcomp : perm' (inlFG g⁻¹) (perm' (inlFG g) ⟨z.1, Or.inr z.2⟩) = ⟨z.1,
          Or.inr z.2⟩ := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]; rfl
        exact congrArg (fun t : X' => t.1) hcomp)
      right_inv := fun z => Subtype.ext (by
        have hcomp : perm' (inlFG g) (perm' (inlFG g⁻¹) ⟨z.1, Or.inr z.2⟩) = ⟨z.1,
          Or.inr z.2⟩ := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]; rfl
        exact congrArg (fun t : X' => t.1) hcomp) }
  -- Block decomposition of `X'`
  let blockOf : Model → Block r
    | Sum.inl (c, _) => (Sum.inl c : Block r)
    | Sum.inr (w, _) => (Sum.inr w : Block r)
  have hblockOf_smul : ∀ (u : FG (r + 1)) (a : Model),
      blockOf (modelSmul u a) = u • blockOf a := by
    intro u; rintro (⟨c, x⟩ | ⟨w, q⟩) <;> rfl
  let B (b : Block r) : Set Var :=
    {p | ∃ hp : p ∈ X', blockOf (eModel.symm ⟨p, hp⟩) = b}
  have hB_sub : ∀ b, B b ⊆ X' := fun _ _ ⟨hp, _⟩ => hp
  have hB_cov : X' ⊆ ⋃ b, B b := fun p hp =>
    Set.mem_iUnion.mpr ⟨blockOf (eModel.symm ⟨p, hp⟩), hp, rfl⟩
  have hB_disj : ∀ b₁ b₂, b₁ ≠ b₂ → Disjoint (B b₁) (B b₂) := fun b₁ b₂ hne =>
    Set.disjoint_left.mpr fun p ⟨_, h₁⟩ ⟨_, h₂⟩ => hne (h₁.symm.trans h₂)
  have hB_base : B (Sum.inl (baseCoset r) : Block r) = st.X := by
    ext p; constructor
    · rintro ⟨hp, hb⟩
      obtain ⟨a, ha⟩ := eModel.surjective ⟨p, hp⟩
      rw [← ha, eModel.symm_apply_apply] at hb
      rcases a with ⟨c, x⟩ | ⟨w, q⟩
      · have hc : c = baseCoset r := Sum.inl.inj hb
        subst hc
        have hpx : x.1 = p := congrArg Subtype.val (by simpa [heModel_apply, toX'] using ha)
        exact hpx ▸ x.2
      · exact nomatch hb
    · intro hpX
      refine ⟨Or.inl hpX, ?_⟩
      have ha : eModel (Sum.inl (baseCoset r, ⟨p, hpX⟩)) = ⟨p, Or.inl hpX⟩ := by
        simp [heModel_apply, toX']
      rw [← ha, eModel.symm_apply_apply]
  let y₁ : Fin (m + 1) × Fin m → Var := fun q => newVar (Sum.inr (1, q))
  have hy₁_inj : Function.Injective y₁ := fun q₁ q₂ h =>
    (Prod.mk.inj (Sum.inr.inj (hnewVar_inj h))).2
  have hB_edge1 : B (Sum.inr (1 : FG (r + 1)) : Block r) = Set.range y₁ := by
    ext p; constructor
    · rintro ⟨hp, hb⟩
      obtain ⟨a, ha⟩ := eModel.surjective ⟨p, hp⟩
      rw [← ha, eModel.symm_apply_apply] at hb
      rcases a with ⟨c, x⟩ | ⟨w, q⟩
      · exact nomatch hb
      · have hw : w = 1 := Sum.inr.inj hb
        subst hw
        exact ⟨q, congrArg Subtype.val ha⟩
    · rintro ⟨q, rfl⟩
      have ha : eModel (Sum.inr (1, q)) = ⟨y₁ q, Or.inr ⟨Sum.inr (1, q), rfl⟩⟩ := rfl
      refine ⟨Or.inr ⟨Sum.inr (1, q), rfl⟩, ?_⟩
      rw [← ha, eModel.symm_apply_apply]
  have hy₁_mem_B : ∀ q, y₁ q ∈ B (Sum.inr 1 : Block r) := fun q => hB_edge1.symm ▸ ⟨q, rfl⟩
  have hy₁_mem_X' : ∀ q, y₁ q ∈ X' := fun q => hB_sub _ (hy₁_mem_B q)
  let totPerm (u : FG (r + 1)) (p : Var) : Var :=
    if hp : p ∈ X' then (perm' u ⟨p, hp⟩).1 else p
  have htotPerm_B : ∀ (u : FG (r + 1)) (b : Block r), totPerm u '' B b = B (u • b) := by
    intro u b; ext p'; constructor
    · rintro ⟨p, ⟨hp, rfl⟩, rfl⟩
      simp only [totPerm, dif_pos hp]
      refine ⟨(perm' u ⟨p, hp⟩).2, ?_⟩
      set a := eModel.symm ⟨p, hp⟩
      have ha : ⟨p, hp⟩ = eModel a := (eModel.apply_symm_apply _).symm
      have hpa : (⟨(perm' u ⟨p, hp⟩).1, (perm' u ⟨p, hp⟩).2⟩ : X') = eModel (modelSmul u a) := by
        simpa [ha] using hperm'_apply u a
      rw [hpa, eModel.symm_apply_apply, hblockOf_smul]
    · rintro ⟨hp', hb'⟩
      let q := (perm' u⁻¹) ⟨p', hp'⟩
      have hqp' : perm' u q = ⟨p', hp'⟩ := by
        simp only [q, map_inv]; exact (perm' u).apply_symm_apply ⟨p', hp'⟩
      refine ⟨q.1, ⟨q.2, ?_⟩, ?_⟩
      · set a := eModel.symm ⟨p', hp'⟩
        have ha : ⟨p', hp'⟩ = eModel a := (eModel.apply_symm_apply _).symm
        have hqa : q = eModel (modelSmul u⁻¹ a) := by simpa [q, ha] using hperm'_apply u⁻¹ a
        rw [show (⟨q.1, q.2⟩ : X') = q from rfl, hqa, eModel.symm_apply_apply,
          hblockOf_smul, hb', inv_smul_smul]
      · simp only [totPerm, dif_pos q.2]; exact congrArg Subtype.val hqp'
  -- Construct generators `gen' : Fin (r + 1) → SemiGL m (LSub X')`
  have hold_ext : ∀ i : Fin r, ∃ σ : LSub X' ≃+* LSub X',
      (∀ x : LSub st.X,
        (σ ⟨x.1, LSub_mono Set.subset_union_left x.2⟩ : Kamb) = ((st.gen i).σ x : Kamb)) ∧
      (∀ z : Z,
        (σ ⟨xK z.1, xK_mem_LSub (Or.inr z.2)⟩ : Kamb) = xK (eZ (FreeGroup.of i) z).1) :=
    fun i => extend_aut_disjoint hdisj (st.gen i).σ (eZ (FreeGroup.of i))
  choose σOld hσOld_X hσOld_Z using hold_ext
  obtain ⟨σLast, hσLast_k0, hσLast_xK⟩ :=
    extend_aut_of_bij X' (perm' (FreeGroup.of (Fin.last r)))
  have hAh_mem : ∀ i j, genericMat v y₁ i j ∈ LSub X' := fun i j => by
    cases j using Fin.cases with
    | zero => exact LSub_mono Set.subset_union_left (hvX i)
    | succ j' => exact xK_mem_LSub (hy₁_mem_X' (i, j'))
  have hdisj_X_edge1 : Disjoint st.X (B (Sum.inr 1 : Block r)) := by
    rw [← hB_base]
    exact hB_disj _ _ fun h => nomatch h
  have hAh_det : (genericMat v y₁).det ≠ 0 :=
    genericMat_det_ne_zero hdisj_X_edge1 hvX hv0 hy₁_mem_B hy₁_inj
  let gen' : Fin (r + 1) → SemiGL m (LSub X') :=
    Fin.lastCases
      { σ := σLast, A := genericMat v y₁, hA := hAh_mem, det_ne := hAh_det }
      (fun i =>
        { σ := σOld i
          A := (st.gen i).A
          hA := fun a b => LSub_mono Set.subset_union_left ((st.gen i).hA a b)
          det_ne := (st.gen i).det_ne })
  have hgen'_last : gen' (Fin.last r) =
      { σ := σLast, A := genericMat v y₁, hA := hAh_mem, det_ne := hAh_det } :=
    Fin.lastCases_last
  have hgen'_cast : ∀ i : Fin r, gen' i.castSucc =
      { σ := σOld i
        A := (st.gen i).A
        hA := fun a b => LSub_mono Set.subset_union_left ((st.gen i).hA a b)
        det_ne := (st.gen i).det_ne } :=
    fun i => Fin.lastCases_castSucc i
  have hgen'_k0 : ∀ (j : Fin (r + 1)) (c : k0),
      applyAut (gen' j).σ (k0_mem_LSub X' c) = k0ToK c := by
    intro j c
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hgen'_last]; exact hσLast_k0 c
    · rw [hgen'_cast i]
      exact (hσOld_X i ⟨k0ToK c, k0_mem_LSub st.X c⟩).trans (st.gen_k0 i c)
  have hgen'_xK : ∀ (j : Fin (r + 1)) (x : X'),
      applyAut (gen' j).σ (xK_mem_LSub x.2) = xK (perm' (FreeGroup.of j) x).1 := by
    intro j x
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hgen'_last]; exact hσLast_xK x
    · rw [hgen'_cast i]; dsimp only
      rcases x with ⟨p, hpX | hpZ⟩
      · have h1 := (hσOld_X i ⟨xK p, xK_mem_LSub hpX⟩).trans (st.gen_xK i ⟨p, hpX⟩)
        have h2 := hperm'_old (FreeGroup.of i) ⟨p, hpX⟩
        exact h1.trans (congrArg xK h2.symm)
      · exact hσOld_Z i ⟨p, hpZ⟩
  let ρ' : FG (r + 1) →* SemiGL m (LSub X') := FreeGroup.lift gen'
  have hρ'_aut : ∀ u : FG (r + 1),
      (∀ c : k0, applyAut (ρ' u).σ (k0_mem_LSub X' c) = k0ToK c) ∧
      (∀ p (hp : p ∈ X'), applyAut (ρ' u).σ (xK_mem_LSub hp) = xK (totPerm u p)) := by
    intro u
    obtain ⟨hk, hx⟩ := lift_aut_k0_xK perm' gen' hgen'_k0 hgen'_xK u
    exact ⟨hk, fun p hp => by simpa [totPerm, dif_pos hp] using hx ⟨p, hp⟩⟩
  have hgen_ext : ∀ i : Fin r,
      SemiExt (LSub_mono (Set.subset_union_left : st.X ⊆ X')) (st.gen i) (gen' i.castSucc) :=
    fun i => ⟨by rw [hgen'_cast i], fun {x} hx => by rw [hgen'_cast i]; exact hσOld_X i ⟨x, hx⟩⟩
  have hρ'_inlFG : ∀ g : FG r,
      SemiExt (LSub_mono (Set.subset_union_left : st.X ⊆ X')) (st.ρ g) (ρ' (inlFG g)) := by
    intro g
    have hhom : ρ'.comp inlFG = FreeGroup.lift (fun i : Fin r => gen' i.castSucc) :=
      by ext i; simp [ρ', inlFG]
    have hcomp : ρ' (inlFG g) = FreeGroup.lift (fun i : Fin r => gen' i.castSucc) g :=
      DFunLike.congr_fun hhom g
    rw [hcomp]
    exact SemiExt.lift (LSub_mono Set.subset_union_left) st.gen _ hgen_ext g
  let hGen : FG (r + 1) := FreeGroup.of (Fin.last r)
  have hρ'_h : ρ' hGen =
      { σ := σLast, A := genericMat v y₁, hA := hAh_mem, det_ne := hAh_det } := by
    simp [ρ', hGen, gen', Fin.lastCases_last]
  have hsend_e0 : semiVec (ρ' hGen) (e0Vec m) (e0Vec_mem m _) = v := by
    ext i
    simp only [semiVec, hρ'_h, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, genericMat,
      Fin.cases_zero, Fin.cases_succ]
    have h0 : applyAut σLast (e0Vec_mem m (LSub X') 0) = 1 := by
      have : e0Vec m 0 = 1 := if_pos rfl
      have hsub : (⟨e0Vec m 0, e0Vec_mem m (LSub X') 0⟩ : LSub X') = 1 := Subtype.ext this
      exact (congrArg (fun t => (σLast t : Kamb)) hsub).trans (applyAut_one σLast)
    have hs : ∀ j' : Fin m, applyAut σLast (e0Vec_mem m (LSub X') j'.succ) = 0 := fun j' => by
      have : e0Vec m j'.succ = 0 := if_neg (Fin.succ_ne_zero j')
      have hsub : (⟨e0Vec m j'.succ, e0Vec_mem m (LSub X') j'.succ⟩ : LSub X') = 0 :=
        Subtype.ext this
      exact (congrArg (fun t => (σLast t : Kamb)) hsub).trans (applyAut_zero σLast)
    simp [h0, hs]
  -- Automorphism action on `LBlock B F`
  have haut_LBlock : ∀ (u : FG (r + 1)) (F : Finset (Block r)) {x : Kamb}
      (hxX' : x ∈ LSub X') (hxF : x ∈ LBlock B F),
      applyAut (ρ' u).σ hxX' ∈ LBlock B (F.image (u • ·)) := by
    intro u F x hxX' hxF
    have hsubU : (⋃ b ∈ F, B b) ⊆ X' := Set.iUnion₂_subset fun b _ => hB_sub b
    have himg := aut_mem_LSub_image (ρ' u).σ (totPerm u) (hρ'_aut u).1 (hρ'_aut u).2 hsubU
      (x := ⟨x, hxX'⟩) hxF
    refine LSub_mono (fun p hp => ?_) himg
    rcases hp with ⟨q, hq, rfl⟩
    obtain ⟨b, hbF, hqB⟩ := Set.mem_iUnion₂.mp hq
    refine Set.mem_iUnion₂.mpr ⟨u • b, Finset.mem_image_of_mem _ hbF, ?_⟩
    rw [← htotPerm_B u b]; exact ⟨q, hqB, rfl⟩
  have hmat_mul_LBlock : ∀ (u₁ u₂ : FG (r + 1)) (P₁ P₂ : Finset (Block r)),
      (∀ i j, (ρ' u₁).A i j ∈ LBlock B P₁) → (∀ i j, (ρ' u₂).A i j ∈ LBlock B P₂) →
      ∀ i j, (ρ' (u₁ * u₂)).A i j ∈ LBlock B (P₁ ∪ P₂.image (u₁ • ·)) := by
    intro u₁ u₂ P₁ P₂ h₁ h₂ i j
    rw [map_mul]
    change ((ρ' u₁).A * mapMat (ρ' u₁).σ (ρ' u₂).A (ρ' u₂).hA) i j ∈ _
    rw [Matrix.mul_apply]
    exact (LBlock B _).sum_mem fun k _ => (LBlock B _).mul_mem
      (LBlock_mono B Finset.subset_union_left (h₁ i k))
      (LBlock_mono B Finset.subset_union_right
        (haut_LBlock u₁ P₂ ((ρ' u₂).hA k j) (h₂ k j)))
  have hmat_inv_LBlock : ∀ (u : FG (r + 1)) (P : Finset (Block r)),
      (∀ i j, (ρ' u).A i j ∈ LBlock B P) →
      ∀ i j, (ρ' u⁻¹).A i j ∈ LBlock B (P.image (u⁻¹ • ·)) := by
    intro u P hP i j
    have hinvP : ∀ a b, (ρ' u).A⁻¹ a b ∈ LBlock B P :=
      inv_mem_subfield (LBlock B P) hP (ρ' u).det_ne
    have hinvX' : ∀ a b, (ρ' u).A⁻¹ a b ∈ LSub X' :=
      inv_mem_subfield (LSub X') (ρ' u).hA (ρ' u).det_ne
    have h := haut_LBlock u⁻¹ P (hinvX' i j) (hinvP i j)
    have hAinv : (ρ' u⁻¹).A i j = applyAut (ρ' u⁻¹).σ (hinvX' i j) := by
      rw [map_inv]; rfl
    rwa [hAinv]
  let bBase : Block r := Sum.inl (baseCoset r)
  let bEdge1 : Block r := Sum.inr 1
  have hLBlock_base : LBlock B ({bBase} : Finset (Block r)) = LSub st.X := by
    rw [LBlock, Finset.set_biUnion_singleton, hB_base]
  have hmat_inlFG : ∀ g : FG r, ∀ i j,
      (ρ' (inlFG g)).A i j ∈ LBlock B ({bBase} : Finset (Block r)) := by
    intro g i j
    rw [hLBlock_base, ← (hρ'_inlFG g).1]
    exact (st.ρ g).hA i j
  have hmat_h : ∀ i j, (ρ' hGen).A i j ∈
      LBlock B ({bBase, bEdge1} : Finset (Block r)) := by
    intro i j
    rw [hρ'_h]; dsimp only
    cases j using Fin.cases with
    | zero =>
      refine LBlock_mono B (fun x hx => by
        have hxb : x = bBase := Finset.mem_singleton.mp hx
        rw [hxb]; exact Finset.mem_insert_self bBase {bEdge1}) ?_
      rw [hLBlock_base]; exact hvX i
    | succ j' =>
      exact xK_mem_LSub (Set.mem_iUnion₂.mpr
        ⟨bEdge1, Finset.mem_insert_of_mem (Finset.mem_singleton_self bEdge1),
          hy₁_mem_B (i, j')⟩)
  have hmat_elem : ∀ D : HypData r, ∀ i j, (ρ' D.elem).A i j ∈ LBlock B D.pathBlocks := by
    intro D
    have hpref : ∀ s : ℕ, s ≤ D.len →
        ∀ i j, (ρ' (D.pref s)).A i j ∈ LBlock B D.pathBlocks := by
      intro s
      induction s with
      | zero =>
        intro _ i j
        rw [Nat.cast_zero, D.pref_zero, map_one]
        exact one_mat_mem (LBlock B D.pathBlocks) i j
      | succ s ih =>
        intro hs
        have hlt : s < D.len := Nat.lt_of_succ_le hs
        have hps : D.pref ((s + 1 : ℕ) : ℤ) = D.pref s * D.step s := by
          rw [Nat.cast_succ]; exact D.pref_add_one s
        rw [hps]
        set g0 := D.g (D.idx s)
        have hfix_g0 : inlFG g0 • baseCoset r = baseCoset r :=
          smul_baseCoset_eq_baseCoset_iff.mpr ⟨g0, rfl⟩
        have hstep_P : ∃ Ps : Finset (Block r),
            (∀ i j, (ρ' (D.step s)).A i j ∈ LBlock B Ps) ∧
            Ps.image (D.pref s • ·) ⊆ D.pathBlocks := by
          unfold HypData.step
          cases he : D.eps (D.idx s)
          · have hhs : hSigned r false = hGen⁻¹ := rfl
            rw [hhs]
            let P1 : Finset (Block r) := ({bBase, bEdge1} : Finset (Block r)).image (hGen⁻¹ • ·)
            let Ps : Finset (Block r) := ({bBase} : Finset (Block r)) ∪ P1.image (inlFG g0 • ·)
            refine ⟨Ps,
              hmat_mul_LBlock _ _ _ _ (hmat_inlFG g0) (hmat_inv_LBlock hGen _ hmat_h), ?_⟩
            intro b hb
            rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
            have hstep_eq : D.pref s * (inlFG g0 * hGen⁻¹) = D.pref ((s : ℤ) + 1) := by
              rw [D.pref_add_one, HypData.step, he, hhs]
            have hstep_eq' : D.pref s * inlFG g0 * hGen⁻¹ = D.pref ((s : ℤ) + 1) := by
              rwa [mul_assoc]
            rcases Finset.mem_union.mp hb' with h1 | h2
            · rw [Finset.mem_singleton.mp h1]
              exact (mem_pathBlocks_inl D _).mpr ⟨s, by omega, by
                change QuotientGroup.mk (D.pref s) = QuotientGroup.mk (D.pref s * 1)
                rw [mul_one]⟩
            · rcases Finset.mem_image.mp h2 with ⟨b'', hb'', rfl⟩
              rcases Finset.mem_image.mp hb'' with ⟨b0, hb0, rfl⟩
              rw [← mul_smul, ← mul_smul, hstep_eq']
              rcases (Finset.mem_insert.mp hb0).imp_right Finset.mem_singleton.mp with rfl | rfl
              · refine (mem_pathBlocks_inl D _).mpr ⟨s + 1, by omega, ?_⟩
                rw [Nat.cast_succ]
                change QuotientGroup.mk (D.pref ((s : ℤ) + 1)) =
                  QuotientGroup.mk (D.pref ((s : ℤ) + 1) * 1)
                rw [mul_one]
              · refine (mem_pathBlocks_inr D _).mpr ⟨s, hlt, ?_⟩
                rw [mul_one, HypData.edgeAxis, if_neg (by simp [he])]
          · have hhs : hSigned r true = hGen := rfl
            rw [hhs]
            let P1 : Finset (Block r) := {bBase, bEdge1}
            let Ps : Finset (Block r) := ({bBase} : Finset (Block r)) ∪ P1.image (inlFG g0 • ·)
            refine ⟨Ps, hmat_mul_LBlock _ _ _ _ (hmat_inlFG g0) hmat_h, ?_⟩
            intro b hb
            rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
            rcases Finset.mem_union.mp hb' with h1 | h2
            · rw [Finset.mem_singleton.mp h1]
              exact (mem_pathBlocks_inl D _).mpr ⟨s, by omega, by
                change QuotientGroup.mk (D.pref s) = QuotientGroup.mk (D.pref s * 1)
                rw [mul_one]⟩
            · rcases Finset.mem_image.mp h2 with ⟨b0, hb0, rfl⟩
              rcases (Finset.mem_insert.mp hb0).imp_right Finset.mem_singleton.mp with rfl | rfl
              · change (Sum.inl (D.pref s • (inlFG g0 • baseCoset r)) : Block r) ∈ D.pathBlocks
                rw [hfix_g0]
                exact (mem_pathBlocks_inl D _).mpr ⟨s, by omega, by
                  change QuotientGroup.mk (D.pref s) = QuotientGroup.mk (D.pref s * 1)
                  rw [mul_one]⟩
              · refine (mem_pathBlocks_inr D _).mpr ⟨s, hlt, ?_⟩
                rw [mul_one, HypData.edgeAxis, if_pos he]
        obtain ⟨Ps, hPs_mat, hPs_sub⟩ := hstep_P
        intro i j
        refine LBlock_mono B (Finset.union_subset (fun _ h => h) hPs_sub) ?_
        exact hmat_mul_LBlock _ _ _ _ (ih hlt.le) hPs_mat i j
    have helem_pref : D.pref (D.len : ℤ) = D.elem := by
      rw [HypData.pref, if_pos (Int.natCast_nonneg D.len), Int.toNat_natCast]; rfl
    rw [← helem_pref]
    exact hpref D.len le_rfl
  -- Minimal support of normalized vector and equivariance outside matrix support `P`
  let getSupp (z : Fin (m + 1) → Kamb) (hz : ∀ i, z i ∈ LSub X') : Finset (Block r) :=
    (exists_min_LBlock B hB_cov hB_disj (normVec_mem (LSub X') hz)).choose
  have hgetSupp : ∀ (z : Fin (m + 1) → Kamb) (hz : ∀ i, z i ∈ LSub X') (F : Finset (Block r)),
      (∀ i, normVec z i ∈ LBlock B F) ↔ getSupp z hz ⊆ F :=
    fun z hz => (exists_min_LBlock B hB_cov hB_disj (normVec_mem (LSub X') hz)).choose_spec
  have hgetSupp_eq : ∀ {z₁ z₂ : Fin (m + 1) → Kamb} (hz₁ : ∀ i, z₁ i ∈ LSub X')
      (hz₂ : ∀ i, z₂ i ∈ LSub X'), z₁ ≠ 0 → projEq z₁ z₂ → getSupp z₁ hz₁ = getSupp z₂ hz₂ := by
    intro z₁ z₂ hz₁ hz₂ hz₁0 hp
    have hnv : normVec z₁ = normVec z₂ := normVec_eq_of_projEq hz₁0 hp
    refine Finset.Subset.antisymm ?_ ?_
    · rw [← hgetSupp z₁ hz₁]; intro i; rw [hnv]; exact (hgetSupp z₂ hz₂ _).mpr Finset.Subset.rfl i
    · rw [← hgetSupp z₂ hz₂]; intro i; rw [← hnv]
      exact (hgetSupp z₁ hz₁ _).mpr Finset.Subset.rfl i
  have hsupp_fwd : ∀ (u : FG (r + 1)) (P : Finset (Block r)),
      (∀ i j, (ρ' u).A i j ∈ LBlock B P) →
      ∀ (z : Fin (m + 1) → Kamb) (hz : ∀ i, z i ∈ LSub X'), z ≠ 0 →
      ∀ b : Block r, b ∉ P →
        b ∈ getSupp (semiVec (ρ' u) z hz) (semiVec_mem (ρ' u) hz) →
        u⁻¹ • b ∈ getSupp z hz := by
    intro u P hP z hz hz0 b hbP hbmem
    let S := getSupp z hz
    have hnvS : ∀ i, normVec z i ∈ LBlock B S := (hgetSupp z hz S).mpr Finset.Subset.rfl
    have hnvX' : ∀ i, normVec z i ∈ LSub X' := normVec_mem (LSub X') hz
    let w := semiVec (ρ' u) (normVec z) hnvX'
    have hw_mem : ∀ i, w i ∈ LBlock B (P ∪ S.image (u • ·)) := fun i => by
      simp only [w, semiVec, Matrix.mulVec, dotProduct]
      exact (LBlock B _).sum_mem fun j _ => (LBlock B _).mul_mem
        (LBlock_mono B Finset.subset_union_left (hP i j))
        (LBlock_mono B Finset.subset_union_right (haut_LBlock u S (hnvX' j) (hnvS j)))
    have hpeq : projEq (semiVec (ρ' u) z hz) w :=
      semiVec_projEq (ρ' u) hz0 hz hnvX' (normVec_spec hz0).1
    have hnv_eq : normVec (semiVec (ρ' u) z hz) = normVec w :=
      normVec_eq_of_projEq (semiVec_ne_zero (ρ' u) hz hz0) hpeq
    have hsub : getSupp (semiVec (ρ' u) z hz) (semiVec_mem (ρ' u) hz) ⊆
        P ∪ S.image (u • ·) := by
      rw [← hgetSupp (semiVec (ρ' u) z hz) (semiVec_mem (ρ' u) hz)]
      intro i; rw [hnv_eq]
      exact normVec_mem (LBlock B _) hw_mem i
    rcases Finset.mem_union.mp (hsub hbmem) with h1 | h2
    · exact absurd h1 hbP
    · rcases Finset.mem_image.mp h2 with ⟨b', hb', rfl⟩
      rwa [inv_smul_smul]
  have hsupp_fix : ∀ (u : FG (r + 1)) (P : Finset (Block r)),
      (∀ i j, (ρ' u).A i j ∈ LBlock B P) →
      ∀ (z : Fin (m + 1) → Kamb) (hz : ∀ i, z i ∈ LSub X'), z ≠ 0 →
      projEq (semiVec (ρ' u) z hz) z →
      ∀ b : Block r, b ∉ P → (b ∈ getSupp z hz ↔ u⁻¹ • b ∈ getSupp z hz) := by
    intro u P hP z hz hz0 hfix b hbP
    have hseq : getSupp (semiVec (ρ' u) z hz) (semiVec_mem (ρ' u) hz) = getSupp z hz :=
      hgetSupp_eq (semiVec_mem (ρ' u) hz) hz (semiVec_ne_zero (ρ' u) hz hz0) hfix
    refine ⟨fun hb => hsupp_fwd u P hP z hz hz0 b hbP (hseq.symm ▸ hb), fun hub => ?_⟩
    have hnot' : u⁻¹ • b ∉ P.image (u⁻¹ • ·) := fun hm => by
      rcases Finset.mem_image.mp hm with ⟨b', hb', heq⟩
      have : b' = b := by
        have := congrArg (u • ·) heq; rwa [smul_inv_smul, smul_inv_smul] at this
      exact hbP (this ▸ hb')
    have hfix_inv : projEq (semiVec (ρ' u⁻¹) z hz) z := by
      rw [map_inv]
      have h1 := semiVec_projEq (ρ' u)⁻¹ (semiVec_ne_zero (ρ' u) hz hz0)
        (semiVec_mem (ρ' u) hz) hz hfix
      rw [semiVec_inv_apply] at h1
      exact projEq_symm h1
    have hseq' : getSupp (semiVec (ρ' u⁻¹) z hz) (semiVec_mem (ρ' u⁻¹) hz) = getSupp z hz :=
      hgetSupp_eq (semiVec_mem (ρ' u⁻¹) hz) hz (semiVec_ne_zero (ρ' u⁻¹) hz hz0) hfix_inv
    have := hsupp_fwd u⁻¹ (P.image (u⁻¹ • ·)) (hmat_inv_LBlock u P hP) z hz hz0
      (u⁻¹ • b) hnot' (hseq'.symm ▸ hub)
    rwa [inv_inv, smul_inv_smul] at this
  -- Key one-step collinearity lemma for `hSigned r b` between two vectors in `LSub st.X`
  have hstep_col : ∀ (b : Bool) (g : FG r) (p q : Fin (m + 1) → Kamb)
      (hp : ∀ i, p i ∈ LSub st.X) (hq : ∀ i, q i ∈ LSub st.X),
      p ≠ 0 → q ≠ 0 →
      projEq (semiVec (ρ' (inlFG g * hSigned r b)) q
        (fun i => LSub_mono Set.subset_union_left (hq i))) p →
      (b = true ∧ projEq q (e0Vec m) ∧
        projEq (semiVec (st.ρ g) v hvX) p) ∨
      (b = false ∧ projEq q v ∧
        projEq (semiVec (st.ρ g) (e0Vec m) (e0Vec_mem m _)) p) := by
    intro b g p q hp hq hp0 hq0 hpeq
    let T : Set Var := st.X ∪ B (Sum.inl (hGen • baseCoset r) : Block r)
    have hT_disj : Disjoint T (B (Sum.inr 1 : Block r)) := by
      refine Disjoint.union_left hdisj_X_edge1 (hB_disj _ _ fun h => nomatch h)
    have hσh_mem : ∀ {x : Kamb} (hx : x ∈ LSub st.X),
        applyAut σLast (LSub_mono Set.subset_union_left hx) ∈ LSub T := fun {x} hx => by
      have himg := aut_mem_LSub_image (ρ' hGen).σ (totPerm hGen) (hρ'_aut hGen).1
        (hρ'_aut hGen).2 (hB_sub bBase)
        (x := ⟨x, LSub_mono Set.subset_union_left hx⟩) (by rwa [hB_base])
      have himg' : applyAut (ρ' hGen).σ (LSub_mono Set.subset_union_left hx) ∈
          LSub (B (hGen • bBase)) := by
        rwa [htotPerm_B hGen bBase] at himg
      have heq : applyAut (ρ' hGen).σ (LSub_mono Set.subset_union_left hx) =
          applyAut σLast (LSub_mono Set.subset_union_left hx) := by rw [hρ'_h]
      rw [← heq]
      exact LSub_mono Set.subset_union_right himg'
    let w : Fin (m + 1) → Kamb := semiVec (st.ρ g⁻¹) p hp
    have hwX : ∀ i, w i ∈ LSub st.X := semiVec_mem (st.ρ g⁻¹) hp
    have hw0 : w ≠ 0 := semiVec_ne_zero (st.ρ g⁻¹) hp hp0
    have hpeq_h : projEq (semiVec (ρ' (hSigned r b)) q
        (fun i => LSub_mono Set.subset_union_left (hq i))) w := by
      have h1 := semiVec_projEq (ρ' (inlFG g⁻¹))
        (semiVec_ne_zero _ _ hq0) (semiVec_mem _ _)
        (fun i => LSub_mono Set.subset_union_left (hp i)) hpeq
      rw [← semiVec_mul, ← map_mul, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul,
        (hρ'_inlFG g⁻¹).semiVec_eq hp] at h1
      exact h1
    cases b
    · right
      have hhs : hSigned r false = hGen⁻¹ := rfl
      rw [hhs] at hpeq_h
      have hpeq_fwd : projEq (semiVec (ρ' hGen) w
          (fun i => LSub_mono Set.subset_union_left (hwX i))) q := by
        have h1 := semiVec_projEq (ρ' hGen) (semiVec_ne_zero _ _ hq0) (semiVec_mem _ _)
          (fun i => LSub_mono Set.subset_union_left (hwX i)) hpeq_h
        rw [← semiVec_mul, ← map_mul, mul_inv_cancel, map_one, semiVec_one] at h1
        exact projEq_symm h1
      rcases projEq_symm hpeq_fwd with ⟨c, hc, hcol⟩
      let z' : Fin (m + 1) → Kamb := fun j =>
        applyAut σLast (LSub_mono Set.subset_union_left (hwX j))
      have hz'T : ∀ j, z' j ∈ LSub T := fun j => hσh_mem (hwX j)
      have hz'0 : z' ≠ 0 := fun h0 => hw0 (funext fun j =>
        (applyAut_eq_zero σLast _).mp (congrFun h0 j))
      have hcol' : (genericMat v y₁).mulVec z' = c • q := by
        have : semiVec (ρ' hGen) w (fun i => LSub_mono Set.subset_union_left (hwX i)) =
            (genericMat v y₁).mulVec z' := by simp [semiVec, hρ'_h, z']
        rw [← this, hcol]
      obtain ⟨hzj, u, hu0, huv⟩ := genericMat_collinear_step hm hT_disj
        (fun i => LSub_mono Set.subset_union_left (hvX i))
        (fun i => LSub_mono Set.subset_union_left (hq i))
        hz'T hv0 hq0 hz'0 hy₁_mem_B hy₁_inj hcol'
      have hwj : ∀ j' : Fin m, w j'.succ = 0 := fun j' =>
        (applyAut_eq_zero σLast _).mp (hzj j')
      have hw0_ne : w 0 ≠ 0 := fun h0 => hw0 (funext fun j =>
        Fin.cases h0 hwj j)
      have hwe0 : projEq (e0Vec m) w := ⟨w 0, hw0_ne, funext fun j => by
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp [e0Vec]
        · simp [e0Vec, hwj j']⟩
      have hgp : projEq (semiVec (st.ρ g) (e0Vec m) (e0Vec_mem m _)) p := by
        have := semiVec_projEq (st.ρ g) (e0Vec_ne_zero m) (e0Vec_mem m _) hwX hwe0
        simpa only [w, ← semiVec_mul, ← map_mul, mul_inv_cancel, map_one, semiVec_one] using this
      exact ⟨rfl, projEq_symm ⟨u, hu0, huv⟩, hgp⟩
    · left
      have hhs : hSigned r true = hGen := rfl
      rw [hhs] at hpeq_h
      rcases projEq_symm hpeq_h with ⟨c, hc, hcol⟩
      let z' : Fin (m + 1) → Kamb := fun j =>
        applyAut σLast (LSub_mono Set.subset_union_left (hq j))
      have hz'T : ∀ j, z' j ∈ LSub T := fun j => hσh_mem (hq j)
      have hz'0 : z' ≠ 0 := fun h0 => hq0 (funext fun j =>
        (applyAut_eq_zero σLast _).mp (congrFun h0 j))
      have hcol' : (genericMat v y₁).mulVec z' = c • w := by
        have : semiVec (ρ' hGen) q (fun i => LSub_mono Set.subset_union_left (hq i)) =
            (genericMat v y₁).mulVec z' := by simp [semiVec, hρ'_h, z']
        rw [← this, hcol]
      obtain ⟨hzj, u, hu0, huv⟩ := genericMat_collinear_step hm hT_disj
        (fun i => LSub_mono Set.subset_union_left (hvX i))
        (fun i => LSub_mono Set.subset_union_left (hwX i))
        hz'T hv0 hw0 hz'0 hy₁_mem_B hy₁_inj hcol'
      have hqj : ∀ j' : Fin m, q j'.succ = 0 := fun j' =>
        (applyAut_eq_zero σLast _).mp (hzj j')
      have hq0_ne : q 0 ≠ 0 := fun h0 => hq0 (funext fun j => Fin.cases h0 hqj j)
      have hqe0 : projEq q (e0Vec m) := projEq_symm ⟨q 0, hq0_ne, funext fun j =>
        Fin.cases (by simp [e0Vec]) (fun j' => by simp [e0Vec, hqj j']) j⟩
      have hgv : projEq (semiVec (st.ρ g) v hvX) p := by
        have := semiVec_projEq (st.ρ g) hv0 hvX hwX ⟨u, hu0, huv⟩
        simpa only [w, ← semiVec_mul, ← map_mul, mul_inv_cancel, map_one, semiVec_one] using this
      exact ⟨rfl, hqe0, hgv⟩
  -- Prove freeness of `ρ'` on `PG(m, LSub X')`!
  have hfree' : ∀ (u : FG (r + 1)), u ≠ 1 →
      ∀ (z : Fin (m + 1) → Kamb) (hz : ∀ i, z i ∈ LSub X'), z ≠ 0 →
      ¬ projEq (semiVec (ρ' u) z hz) z := by
    intro u hu z hz hz0 hfix
    rcases trichotomy_conj u hu with ⟨g, s, hg, hconj⟩ | ⟨D, s, hconj⟩
    · -- Elliptic case
      let zs := semiVec (ρ' s) z hz
      have hzs : ∀ i, zs i ∈ LSub X' := semiVec_mem (ρ' s) hz
      have hzs0 : zs ≠ 0 := semiVec_ne_zero (ρ' s) hz hz0
      have hfix_g : projEq (semiVec (ρ' (inlFG g)) zs hzs) zs := by
        rw [← hconj, map_mul, map_mul, map_inv]
        exact semiVec_fix_conj (ρ' s) (ρ' u) hz0 hz hfix
      have hinv := hsupp_fix (inlFG g) ({bBase} : Finset (Block r)) (hmat_inlFG g)
        zs hzs hzs0 hfix_g
      have hsub : getSupp zs hzs ⊆ ({bBase} : Finset (Block r)) := fun b hb =>
        Finset.mem_singleton.mpr
          (elliptic_support_subset hg (getSupp zs hzs)
            (fun b' hne => hinv b' (fun hm => hne (Finset.mem_singleton.mp hm))) b hb)
      have hnvX : ∀ i, normVec zs i ∈ LSub st.X := by
        rw [← hLBlock_base]; exact (hgetSupp zs hzs _).mpr hsub
      have hnv0 : normVec zs ≠ 0 := (normVec_spec hzs0).2
      have hfix_nv : projEq (semiVec (st.ρ g) (normVec zs) hnvX) (normVec zs) := by
        rw [← (hρ'_inlFG g).semiVec_eq hnvX]
        have h1 := semiVec_projEq (ρ' (inlFG g)) hzs0 hzs
          (fun i => LSub_mono Set.subset_union_left (hnvX i)) (normVec_spec hzs0).1
        exact projEq_trans (projEq_symm h1) (projEq_trans hfix_g (normVec_spec hzs0).1)
      exact st.free g hg (normVec zs) hnvX hnv0 hfix_nv
    · -- Hyperbolic case
      let p0 := semiVec (ρ' s) z hz
      have hp0_mem : ∀ i, p0 i ∈ LSub X' := semiVec_mem (ρ' s) hz
      have hp0_0 : p0 ≠ 0 := semiVec_ne_zero (ρ' s) hz hz0
      have hfix0 : projEq (semiVec (ρ' D.elem) p0 hp0_mem) p0 := by
        rw [← hconj, map_mul, map_mul, map_inv]
        exact semiVec_fix_conj (ρ' s) (ρ' u) hz0 hz hfix
      let pj (j : ℕ) : Fin (m + 1) → Kamb := normVec (semiVec (ρ' (D.pref j)⁻¹) p0 hp0_mem)
      have hpj_0 : ∀ j, pj j ≠ 0 := fun j =>
        (normVec_spec (semiVec_ne_zero (ρ' (D.pref j)⁻¹) hp0_mem hp0_0)).2
      have hpj_X : ∀ j i, pj j i ∈ LSub st.X := by
        intro j
        let qj := semiVec (ρ' (D.pref j)⁻¹) p0 hp0_mem
        have hqj_mem : ∀ i, qj i ∈ LSub X' := semiVec_mem _ hp0_mem
        have hqj_0 : qj ≠ 0 := semiVec_ne_zero _ hp0_mem hp0_0
        have hfix_j : projEq (semiVec (ρ' (D.rotate j).elem) qj hqj_mem) qj := by
          have h := semiVec_fix_conj (ρ' (D.pref j)⁻¹) (ρ' D.elem) hp0_0 hp0_mem hfix0
          have helem : ρ' (D.rotate j).elem =
              ρ' (D.pref j)⁻¹ * ρ' D.elem * (ρ' (D.pref j)⁻¹)⁻¹ := by
            rw [D.rotate_elem, map_mul, map_mul, map_inv, inv_inv]
          rwa [← helem] at h
        have hinv := hsupp_fix (D.rotate j).elem (D.rotate j).pathBlocks
          (hmat_elem (D.rotate j)) qj hqj_mem hqj_0 hfix_j
        have hsub : getSupp qj hqj_mem ⊆ ({bBase} : Finset (Block r)) := fun b hb =>
          Finset.mem_singleton.mpr
            (hyperbolic_support_subset (D.rotate j) (getSupp qj hqj_mem) hinv b hb)
        rw [← hLBlock_base]
        exact (hgetSupp qj hqj_mem _).mpr hsub
      have hpj_step : ∀ j : ℕ, projEq
          (semiVec (ρ' (inlFG (D.g (D.idx j)) * hSigned r (D.eps (D.idx j)))) (pj (j + 1))
            (fun i => LSub_mono Set.subset_union_left (hpj_X (j + 1) i))) (pj j) := by
        intro j
        let raw (k : ℕ) := semiVec (ρ' (D.pref k)⁻¹) p0 hp0_mem
        have hraw_mem : ∀ k i, raw k i ∈ LSub X' := fun k => semiVec_mem _ hp0_mem
        have hraw_0 : ∀ k, raw k ≠ 0 := fun k => semiVec_ne_zero _ hp0_mem hp0_0
        have hraw_eq : semiVec (ρ' (D.step j)) (raw (j + 1)) (hraw_mem (j + 1)) = raw j := by
          simp only [raw, ← semiVec_mul, ← map_mul, Nat.cast_succ, D.pref_add_one,
            mul_inv_rev, mul_inv_cancel_left]
        have h1 := semiVec_projEq (ρ' (D.step j)) (hraw_0 (j + 1)) (hraw_mem (j + 1))
          (fun i => LSub_mono Set.subset_union_left (hpj_X (j + 1) i))
          (normVec_spec (hraw_0 (j + 1))).1
        rw [hraw_eq] at h1
        exact projEq_trans (projEq_symm h1) (normVec_spec (hraw_0 j)).1
      have hc0 := hstep_col (D.eps (D.idx 0)) (D.g (D.idx 0)) (pj 0) (pj 1)
        (hpj_X 0) (hpj_X 1) (hpj_0 0) (hpj_0 1) (hpj_step 0)
      have hc1 := hstep_col (D.eps (D.idx 1)) (D.g (D.idx 1)) (pj 1) (pj 2)
        (hpj_X 1) (hpj_X 2) (hpj_0 1) (hpj_0 2) (hpj_step 1)
      have hidx0 : D.idx 0 = 0 := D.idx_nat 0 D.len_pos
      have hg1_eq : D.g (D.idx 1) = D.g 1 := by
        have := D.g_idx_add_one 0; rwa [zero_add, hidx0, zero_add] at this
      have he1_eq : D.eps (D.idx 1) = D.eps 1 := by
        have := D.eps_idx_add_one 0; rwa [zero_add, hidx0, zero_add] at this
      rw [hidx0] at hc0
      rw [hg1_eq, he1_eq] at hc1
      rcases hc0 with ⟨he0, hq0, _⟩ | ⟨he0, hq0, _⟩ <;>
        rcases hc1 with ⟨he1, _, hgp1⟩ | ⟨he1, _, hgp1⟩
      · -- (true, true): `semiVec (st.ρ (D.g 1)) v ~ pj 1 ~ e0`, so `st.ρ (D.g 1)⁻¹ e0 ~ v`
        have hv_e0 : projEq (semiVec (st.ρ (D.g 1)) v hvX) (e0Vec m) := projEq_trans hgp1 hq0
        have horb := semiVec_projEq (st.ρ (D.g 1)⁻¹)
          (semiVec_ne_zero _ hvX hv0) (semiVec_mem _ hvX) (e0Vec_mem m _) hv_e0
        rw [← semiVec_mul, ← map_mul, inv_mul_cancel, map_one, semiVec_one] at horb
        exact hnotOrb (D.g 1)⁻¹ (projEq_symm horb)
      · -- (true, false): `semiVec (st.ρ (D.g 1)) e0 ~ pj 1 ~ e0`, contradicts freeness / no_cancel
        have hfix_e0 : projEq (semiVec (st.ρ (D.g 1)) (e0Vec m) (e0Vec_mem m _)) (e0Vec m) :=
          projEq_trans hgp1 hq0
        have hg1_ne : D.g 1 ≠ 1 := D.no_cancel 0 (by rw [he0, he1]; rfl)
        exact st.free (D.g 1) hg1_ne (e0Vec m) (e0Vec_mem m _) (e0Vec_ne_zero m) hfix_e0
      · -- (false, true): `semiVec (st.ρ (D.g 1)) v ~ pj 1 ~ v`, contradicts freeness / no_cancel
        have hfix_v : projEq (semiVec (st.ρ (D.g 1)) v hvX) v := projEq_trans hgp1 hq0
        have hg1_ne : D.g 1 ≠ 1 := D.no_cancel 0 (by rw [he0, he1]; rfl)
        exact st.free (D.g 1) hg1_ne v hvX hv0 hfix_v
      · -- (false, false): `semiVec (st.ρ (D.g 1)) e0 ~ pj 1 ~ v`, contradicts `hnotOrb`
        exact hnotOrb (D.g 1) (projEq_trans hgp1 hq0)
  let st' : Stage m (r + 1) :=
    { t := st.t + 1
      X := X'
      hX_sub := hX'_sub
      hX_cnt := hX'_cnt
      perm := perm'
      gen := gen'
      gen_k0 := hgen'_k0
      gen_xK := hgen'_xK
      free := hfree' }
  refine ⟨st', ⟨Set.subset_union_left, hgen_ext⟩, ?_⟩
  change projEq (semiVec (ρ' hGen) (e0Vec m) (e0Vec_mem m _)) v
  rw [hsend_e0]; exact projEq_refl v

/-! ### Countable transfinite union yielding a sharply transitive subgroup in `ACF_0` -/

lemma countable_finsupp (A B : Type*) [Countable A] [Countable B] [Zero B] :
    Countable (A →₀ B) := by
  classical
  let f : (A →₀ B) → Σ s : Finset A, (s → B) := fun g => ⟨g.support, fun x => g x.1⟩
  refine Function.Injective.countable (f := f) fun g₁ g₂ h => Finsupp.ext fun a => ?_
  have hs : g₁.support = g₂.support := congrArg Sigma.fst h
  by_cases ha : a ∈ g₁.support
  · have hfn : ∀ x : g₁.support, g₁ x.1 = g₂ x.1 := fun x => by
      have h2 : HEq (fun y : g₁.support => g₁ y.1) (fun y : g₂.support => g₂ y.1) :=
        (Sigma.mk.inj h).2
      revert h2
      have : ∀ (s₁ s₂ : Finset A) (hs : s₁ = s₂) (u₁ : s₁ → B) (u₂ : s₂ → B),
          HEq u₁ u₂ → ∀ x : s₁, u₁ x = u₂ ⟨x.1, hs ▸ x.2⟩ := by
        rintro s _ rfl u₁ u₂ hu x; rw [eq_of_heq hu]
      exact fun h2 => this _ _ hs _ _ h2 x
    exact hfn ⟨a, ha⟩
  · have ha₂ : a ∉ g₂.support := hs ▸ ha
    rw [Finsupp.notMem_support_iff.mp ha, Finsupp.notMem_support_iff.mp ha₂]

lemma countable_of_isAlgebraic (F K : Type*) [Field F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [Countable F] : Countable K := by
  classical
  have : Countable (Polynomial F) :=
    have : Countable (ℕ →₀ F) := countable_finsupp ℕ F
    Function.Injective.countable
      (f := fun P : Polynomial F => (⟨P.support, P.coeff, fun _ => Polynomial.mem_support_iff⟩ :
        ℕ →₀ F))
      fun _ _ h => Polynomial.ext fun n => DFunLike.congr_fun h n
  let rootsOf (P : Polynomial F) : Set K :=
    if P = 0 then ∅ else {x : K | Polynomial.aeval x P = 0}
  have hfin : ∀ P : Polynomial F, (rootsOf P).Finite := fun P => by
    by_cases hP : P = 0
    · simp [rootsOf, hP]
    · have hmap0 : P.map (algebraMap F K) ≠ 0 := Polynomial.map_ne_zero hP
      have hsub : rootsOf P ⊆ ↑((P.map (algebraMap F K)).roots.toFinset) := by
        intro x hx
        have hx0 : Polynomial.aeval x P = 0 := by
          have : x ∈ {y : K | Polynomial.aeval y P = 0} := by
            simpa only [rootsOf, if_neg hP] using hx
          exact this
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap0,
          Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
        exact hx0
      exact (Finset.finite_toSet _).subset hsub
  have hcov : (Set.univ : Set K) = ⋃ P : Polynomial F, rootsOf P := by
    ext x; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    refine ⟨minpoly F x, ?_⟩
    have halg : IsIntegral F x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    simp [rootsOf, minpoly.ne_zero halg, minpoly.aeval F x]
  have hcnt : (Set.univ : Set K).Countable := by
    rw [hcov]; exact Set.countable_iUnion fun P => (hfin P).countable
  exact Set.countable_univ_iff.mp hcnt

lemma countable_kamb : Countable Kamb := by
  have : IsAlgClosure ℚ k0 := AlgebraicClosure.instIsAlgClosure ℚ
  have : Countable k0 := countable_of_isAlgebraic ℚ k0
  have : Countable (Var →₀ ℕ) := countable_finsupp Var ℕ
  have : Countable ((Var →₀ ℕ) →₀ k0) := countable_finsupp (Var →₀ ℕ) k0
  have : Countable Poly :=
    Function.Injective.countable
      (f := fun p : Poly => (⟨p.support, fun d => MvPolynomial.coeff d p,
        fun _ => MvPolynomial.mem_support_iff⟩ : (Var →₀ ℕ) →₀ k0))
      fun _ _ h => MvPolynomial.ext _ _ fun d => DFunLike.congr_fun h d
  have : Countable RatFn :=
    Function.Surjective.countable (f := fun p : Poly × nonZeroDivisors Poly =>
      IsLocalization.mk' RatFn p.1 p.2) (fun q => by
        obtain ⟨ab, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors Poly) q
        exact ⟨ab, h⟩)
  have : IsAlgClosure RatFn Kamb := AlgebraicClosure.instIsAlgClosure RatFn
  exact countable_of_isAlgebraic RatFn Kamb

lemma glue_directed_aut (F : ℕ → Subfield Kamb) (hmono : Monotone F)
    (Ksub : Subfield Kamb) (hle : ∀ N, F N ≤ Ksub)
    (hcov : ∀ x ∈ Ksub, ∃ N, x ∈ F N)
    (k : ℕ) (σN : ∀ N, k ≤ N → (F N ≃+* F N))
    (hcompat : ∀ {N₁ N₂ : ℕ} (h₁ : k ≤ N₁) (h₂ : N₁ ≤ N₂) {x : Kamb} (hx : x ∈ F N₁),
      applyAut (σN N₂ (le_trans h₁ h₂)) (hmono h₂ hx) = applyAut (σN N₁ h₁) hx) :
    ∃ σ : Ksub ≃+* Ksub, ∀ (N : ℕ) (hN : k ≤ N) {x : Kamb} (hx : x ∈ F N),
      applyAut σ (hle N hx) = applyAut (σN N hN) hx := by
  have hcompat_inv : ∀ {N₁ N₂ : ℕ} (h₁ : k ≤ N₁) (h₂ : N₁ ≤ N₂) {x : Kamb} (hx : x ∈ F N₁),
      applyAut (σN N₂ (le_trans h₁ h₂))⁻¹ (hmono h₂ hx) = applyAut (σN N₁ h₁)⁻¹ hx := by
    intro N₁ N₂ h₁ h₂ x hx
    have hy := hcompat h₁ h₂ (applyAut_mem (σN N₁ h₁)⁻¹ hx)
    rw [applyAut_cancel_inv] at hy
    have hsub : (⟨x, hmono h₂ hx⟩ : F N₂) =
        ⟨applyAut (σN N₂ (le_trans h₁ h₂)) (hmono h₂ (applyAut_mem (σN N₁ h₁)⁻¹ hx)), _⟩ :=
      Subtype.ext hy.symm
    exact (congrArg (fun t => ((σN N₂ (le_trans h₁ h₂))⁻¹ t : Kamb)) hsub).trans
      (applyAut_inv_cancel _ _)
  let fwd (x : Ksub) : Ksub :=
    let k₀ := (hcov x.1 x.2).choose
    let hk₀ : x.1 ∈ F k₀ := (hcov x.1 x.2).choose_spec
    let N := max k k₀
    let hxN : x.1 ∈ F N := hmono (le_max_right k k₀) hk₀
    ⟨applyAut (σN N (le_max_left k k₀)) hxN, hle N (applyAut_mem _ hxN)⟩
  have hfwd : ∀ (N : ℕ) (hN : k ≤ N) {x : Kamb} (hx : x ∈ F N),
      (fwd ⟨x, hle N hx⟩ : Kamb) = applyAut (σN N hN) hx := by
    intro N hN x hx
    let k₀ := (hcov x (hle N hx)).choose
    let hk₀ : x ∈ F k₀ := (hcov x (hle N hx)).choose_spec
    let N₁ := max k k₀
    let hxN₁ : x ∈ F N₁ := hmono (le_max_right k k₀) hk₀
    exact (hcompat (le_max_left k k₀) (le_max_left N₁ N) hxN₁).symm.trans
      (hcompat hN (le_max_right N₁ N) hx)
  let bwd (x : Ksub) : Ksub :=
    let k₀ := (hcov x.1 x.2).choose
    let hk₀ : x.1 ∈ F k₀ := (hcov x.1 x.2).choose_spec
    let N := max k k₀
    let hxN : x.1 ∈ F N := hmono (le_max_right k k₀) hk₀
    ⟨applyAut (σN N (le_max_left k k₀))⁻¹ hxN, hle N (applyAut_mem _ hxN)⟩
  have hbwd : ∀ (N : ℕ) (hN : k ≤ N) {x : Kamb} (hx : x ∈ F N),
      (bwd ⟨x, hle N hx⟩ : Kamb) = applyAut (σN N hN)⁻¹ hx := by
    intro N hN x hx
    let k₀ := (hcov x (hle N hx)).choose
    let hk₀ : x ∈ F k₀ := (hcov x (hle N hx)).choose_spec
    let N₁ := max k k₀
    let hxN₁ : x ∈ F N₁ := hmono (le_max_right k k₀) hk₀
    exact (hcompat_inv (le_max_left k k₀) (le_max_left N₁ N) hxN₁).symm.trans
      (hcompat_inv hN (le_max_right N₁ N) hx)
  refine ⟨{
    toFun := fwd
    invFun := bwd
    left_inv := fun x => Subtype.ext (by
      obtain ⟨k₀, hk₀⟩ := hcov x.1 x.2
      let N := max k k₀
      have hxN : x.1 ∈ F N := hmono (le_max_right k k₀) hk₀
      have hN : k ≤ N := le_max_left k k₀
      have hsub : fwd x = ⟨_, hle N (applyAut_mem (σN N hN) hxN)⟩ := Subtype.ext (hfwd N hN hxN)
      rw [hsub, hbwd N hN (applyAut_mem _ hxN), applyAut_inv_cancel])
    right_inv := fun x => Subtype.ext (by
      obtain ⟨k₀, hk₀⟩ := hcov x.1 x.2
      let N := max k k₀
      have hxN : x.1 ∈ F N := hmono (le_max_right k k₀) hk₀
      have hN : k ≤ N := le_max_left k k₀
      have hsub : bwd x = ⟨_, hle N (applyAut_mem (σN N hN)⁻¹ hxN)⟩ := Subtype.ext (hbwd N hN hxN)
      rw [hsub, hfwd N hN (applyAut_mem _ hxN), applyAut_cancel_inv])
    map_mul' := fun x y => Subtype.ext (by
      obtain ⟨kx, hkx⟩ := hcov x.1 x.2
      obtain ⟨ky, hky⟩ := hcov y.1 y.2
      let N := max k (max kx ky)
      have hN : k ≤ N := le_max_left _ _
      have hxN : x.1 ∈ F N := hmono (le_trans (le_max_left kx ky) (le_max_right k _)) hkx
      have hyN : y.1 ∈ F N := hmono (le_trans (le_max_right kx ky) (le_max_right k _)) hky
      exact (hfwd N hN ((F N).mul_mem hxN hyN)).trans
        ((applyAut_mul _ hxN hyN).trans
          (congrArg₂ (· * ·) (hfwd N hN hxN).symm (hfwd N hN hyN).symm)))
    map_add' := fun x y => Subtype.ext (by
      obtain ⟨kx, hkx⟩ := hcov x.1 x.2
      obtain ⟨ky, hky⟩ := hcov y.1 y.2
      let N := max k (max kx ky)
      have hN : k ≤ N := le_max_left _ _
      have hxN : x.1 ∈ F N := hmono (le_trans (le_max_left kx ky) (le_max_right k _)) hkx
      have hyN : y.1 ∈ F N := hmono (le_trans (le_max_right kx ky) (le_max_right k _)) hky
      exact (hfwd N hN ((F N).add_mem hxN hyN)).trans
        ((applyAut_add _ hxN hyN).trans
          (congrArg₂ (· + ·) (hfwd N hN hxN).symm (hfwd N hN hyN).symm)))
  }, hfwd⟩

noncomputable def inlFGLe {a b : ℕ} (h : a ≤ b) : FG a →* FG b :=
  FreeGroup.lift (fun i : Fin a => FreeGroup.of (Fin.castLE h i))

lemma inlFGLe_refl (a : ℕ) (h : a ≤ a) : inlFGLe h = MonoidHom.id (FG a) := by
  ext i
  simp only [inlFGLe, FreeGroup.lift_apply_of, MonoidHom.id_apply]; rfl

lemma inlFGLe_injective {a b : ℕ} (h : a ≤ b) : Function.Injective (inlFGLe h) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero =>
    intro u₁ u₂ heq
    rwa [inlFGLe_refl a (Nat.le_add_right a 0)] at heq
  | succ d ih =>
    have hcomp : inlFGLe (Nat.le_add_right a (d + 1)) =
        inlFG.comp (inlFGLe (Nat.le_add_right a d)) := by
      ext i
      simp only [inlFGLe, inlFG, MonoidHom.coe_comp, Function.comp_apply,
        FreeGroup.lift_apply_of]; rfl
    rw [hcomp]
    exact (inlFG_injective (a + d)).comp (ih (Nat.le_add_right a d))

lemma exists_sharply_transitive_acf0 {m : ℕ} (hm : 0 < m) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (G : Subgroup (PGammaL m K)), ActsSharplyTransitively G := by
  classical
  have : Countable Kamb := countable_kamb
  let NzVec := {w : Fin (m + 1) → Kamb // w ≠ 0}
  have : Nonempty NzVec := ⟨⟨e0Vec m, e0Vec_ne_zero m⟩⟩
  obtain ⟨enumVec, henum_surj⟩ := exists_surjective_nat NzVec
  let nextPack (k : ℕ) (pk : Σ r : ℕ, Stage m r) : Σ r : ℕ, Stage m r :=
    let w := (enumVec k.unpair.1).1
    let hw0 := (enumVec k.unpair.1).2
    if h : (∀ i, w i ∈ LSub pk.2.X) ∧
        (∀ u : FG pk.1, ¬ projEq (semiVec (pk.2.ρ u) (e0Vec m) (e0Vec_mem m _)) w) then
      ⟨pk.1 + 1, (extendStage hm pk.2 w hw0 h.1 h.2).choose⟩
    else pk
  let chain : ℕ → Σ r : ℕ, Stage m r := fun k => Nat.rec ⟨0, stage0 m⟩ nextPack k
  have hchain_step : ∀ k,
      ∃ (hr : (chain k).1 ≤ (chain (k + 1)).1) (hsub : (chain k).2.X ⊆ (chain (k + 1)).2.X),
        ∀ i : Fin (chain k).1,
          SemiExt (LSub_mono hsub) ((chain k).2.gen i)
            ((chain (k + 1)).2.gen (Fin.castLE hr i)) := by
    intro k
    have aux : ∀ pk : Σ r, Stage m r,
        ∃ (hr : pk.1 ≤ (nextPack k pk).1) (hsub : pk.2.X ⊆ (nextPack k pk).2.X),
          ∀ i : Fin pk.1,
            SemiExt (LSub_mono hsub) (pk.2.gen i) ((nextPack k pk).2.gen (Fin.castLE hr i)) := by
      intro pk
      by_cases h : (∀ i, (enumVec k.unpair.1).1 i ∈ LSub pk.2.X) ∧
          (∀ u : FG pk.1,
            ¬ projEq (semiVec (pk.2.ρ u) (e0Vec m) (e0Vec_mem m _)) (enumVec k.unpair.1).1)
      · have hnp : nextPack k pk =
            ⟨pk.1 + 1, (extendStage hm pk.2 (enumVec k.unpair.1).1
              (enumVec k.unpair.1).2 h.1 h.2).choose⟩ := dif_pos h
        obtain ⟨hsub, hgen⟩ := (extendStage hm pk.2 (enumVec k.unpair.1).1
          (enumVec k.unpair.1).2 h.1 h.2).choose_spec.1
        rw [hnp]
        exact ⟨Nat.le_succ pk.1, hsub, hgen⟩
      · have hnp : nextPack k pk = pk := dif_neg h
        rw [hnp]
        exact ⟨le_rfl, Set.Subset.rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩
    exact aux (chain k)
  have hchain_le : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ →
      ∃ (hr : (chain k₁).1 ≤ (chain k₂).1) (hsub : (chain k₁).2.X ⊆ (chain k₂).2.X),
        ∀ i : Fin (chain k₁).1,
          SemiExt (LSub_mono hsub) ((chain k₁).2.gen i)
            ((chain k₂).2.gen (Fin.castLE hr i)) := by
    intro k₁ k₂ hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction d with
    | zero => exact ⟨le_rfl, Set.Subset.rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩
    | succ d ih =>
      obtain ⟨hr₁, hsub₁, hgen₁⟩ := ih
      rw [← Nat.add_assoc]
      obtain ⟨hr₂, hsub₂, hgen₂⟩ := hchain_step (k₁ + d)
      refine ⟨le_trans hr₁ hr₂, Set.Subset.trans hsub₁ hsub₂, fun i => ?_⟩
      obtain ⟨hA₁, hσ₁⟩ := hgen₁ i
      obtain ⟨hA₂, hσ₂⟩ := hgen₂ (Fin.castLE hr₁ i)
      exact ⟨hA₁.trans hA₂, fun {x} hx => (hσ₂ (LSub_mono hsub₁ hx)).trans (hσ₁ hx)⟩
  have hr_mono : Monotone (fun k => (chain k).1) := fun _ _ h => (hchain_le h).choose
  have hX_mono : Monotone (fun k => (chain k).2.X) := fun _ _ h => (hchain_le h).choose_spec.choose
  have hgen_compat : ∀ {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (i : Fin (chain k₁).1),
      SemiExt (LSub_mono (hX_mono h)) ((chain k₁).2.gen i)
        ((chain k₂).2.gen (Fin.castLE (hr_mono h) i)) :=
    fun h => (hchain_le h).choose_spec.choose_spec
  let Xinf : Set Var := ⋃ k, (chain k).2.X
  let Ksub : Subfield Kamb := LSub Xinf
  have hL_le : ∀ k, LSub (chain k).2.X ≤ Ksub :=
    fun k => LSub_mono (Set.subset_iUnion (fun k => (chain k).2.X) k)
  have hKsub_mem : ∀ x ∈ Ksub, ∃ k, x ∈ LSub (chain k).2.X := fun x hx => by
    have hx' : x ∈ ⨆ k, LSub (chain k).2.X := (LSub_iUnion _ hX_mono) ▸ hx
    rwa [Subfield.mem_iSup_of_directed
      (Monotone.directed_le fun a b h => LSub_mono (hX_mono h))] at hx'
  have hglue_aut : ∀ (k : ℕ) (i : Fin (chain k).1),
      ∃ σ : Ksub ≃+* Ksub, ∀ (N : ℕ) (hN : k ≤ N) {x : Kamb} (hx : x ∈ LSub (chain N).2.X),
        applyAut σ (hL_le N hx) =
          applyAut ((chain N).2.gen (Fin.castLE (hr_mono hN) i)).σ hx :=
    fun k i => glue_directed_aut (fun N => LSub (chain N).2.X)
      (fun _ _ h => LSub_mono (hX_mono h)) Ksub hL_le hKsub_mem k
      (fun N hN => ((chain N).2.gen (Fin.castLE (hr_mono hN) i)).σ)
      (fun {_ _} h₁ h₂ {_} hx => (hgen_compat h₂ (Fin.castLE (hr_mono h₁) i)).2 hx)
  choose σInf hσInf using hglue_aut
  let genInf (k : ℕ) (i : Fin (chain k).1) : SemiGL m Ksub :=
    { σ := σInf k i
      A := ((chain k).2.gen i).A
      hA := fun a b => hL_le k (((chain k).2.gen i).hA a b)
      det_ne := ((chain k).2.gen i).det_ne }
  have hgenInf_ext : ∀ {k N : ℕ} (hN : k ≤ N) (i : Fin (chain k).1),
      SemiExt (hL_le N) ((chain N).2.gen (Fin.castLE (hr_mono hN) i)) (genInf k i) :=
    fun {k N} hN i => ⟨(hgen_compat hN i).1.symm, fun {x} hx => hσInf k i N hN hx⟩
  have hgenInf_eq : ∀ {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (i : Fin (chain k₁).1),
      genInf k₁ i = genInf k₂ (Fin.castLE (hr_mono h) i) := by
    intro k₁ k₂ h i
    refine SemiGL.ext (RingEquiv.ext fun x => Subtype.ext ?_) (hgen_compat h i).1
    obtain ⟨k₀, hk₀⟩ := hKsub_mem x.1 x.2
    let N := max k₂ k₀
    have hxN : x.1 ∈ LSub (chain N).2.X := LSub_mono (hX_mono (le_max_right k₂ k₀)) hk₀
    have h2 : k₂ ≤ N := le_max_left k₂ k₀
    have h1 : k₁ ≤ N := le_trans h h2
    exact (hσInf k₁ i N h1 hxN).trans (hσInf k₂ (Fin.castLE (hr_mono h) i) N h2 hxN).symm
  let ρInf (k : ℕ) : FG (chain k).1 →* SemiGL m Ksub := FreeGroup.lift (genInf k)
  have hρInf_ext : ∀ {k N : ℕ} (hN : k ≤ N) (u : FG (chain k).1),
      SemiExt (hL_le N) ((chain N).2.ρ (inlFGLe (hr_mono hN) u)) (ρInf k u) := by
    intro k N hN u
    have hcomp : (chain N).2.ρ (inlFGLe (hr_mono hN) u) =
        FreeGroup.lift (fun i : Fin (chain k).1 =>
          (chain N).2.gen (Fin.castLE (hr_mono hN) i)) u := by
      have hhom : (chain N).2.ρ.comp (inlFGLe (hr_mono hN)) =
          FreeGroup.lift (fun i : Fin (chain k).1 =>
            (chain N).2.gen (Fin.castLE (hr_mono hN) i)) := by
        ext i; simp [Stage.ρ, inlFGLe]
      exact DFunLike.congr_fun hhom u
    rw [hcomp]
    exact SemiExt.lift (hL_le N) _ (genInf k) (hgenInf_ext hN) u
  let φInf (k : ℕ) : FG (chain k).1 →* PGammaL m Ksub :=
    (semiToPGammaL Ksub).comp (ρInf k)
  have hφInf_mono : Monotone (fun k => (φInf k).range) := by
    rintro k₁ k₂ h _ ⟨u, rfl⟩
    refine ⟨inlFGLe (hr_mono h) u, ?_⟩
    have hcomp : ρInf k₂ (inlFGLe (hr_mono h) u) = ρInf k₁ u := by
      have hhom : (ρInf k₂).comp (inlFGLe (hr_mono h)) = ρInf k₁ := by
        ext i; simp [ρInf, inlFGLe, (hgenInf_eq h i).symm]
      exact DFunLike.congr_fun hhom u
    simp [φInf, hcomp]
  let G : Subgroup (PGammaL m Ksub) := ⨆ k, (φInf k).range
  have hmem_G : ∀ g, g ∈ G ↔ ∃ k u, φInf k u = g := fun g => by
    rw [Subgroup.mem_iSup_of_directed hφInf_mono.directed_le]
    simp [MonoidHom.mem_range]
  have hvec_stage : ∀ v : Fin (m + 1) → Ksub, ∃ k, ∀ i, (v i : Kamb) ∈ LSub (chain k).2.X := by
    intro v
    choose ki hki using fun i => hKsub_mem (v i).1 (v i).2
    let k := Finset.univ.sup ki
    exact ⟨k, fun i => LSub_mono (hX_mono (Finset.le_sup (f := ki) (Finset.mem_univ i))) (hki i)⟩
  -- Freeness of `G` on `PG(m, Ksub)`
  have hG_free : ActsFreely G := by
    intro ⟨g, hgG⟩ hg1 p hfix
    obtain ⟨k₁, u, hgu⟩ := (hmem_G g).mp hgG
    subst hgu
    have hu1 : u ≠ 1 := fun h1 => hg1 (Subtype.ext (by simp [h1]))
    let v := p.rep
    have hv : v ≠ 0 := p.rep_nonzero
    rw [← Projectivization.mk_rep p] at hfix
    obtain ⟨k₂, hk₂⟩ := hvec_stage v
    let N := max k₁ k₂
    have hvN : ∀ i, (v i : Kamb) ∈ LSub (chain N).2.X :=
      fun i => LSub_mono (hX_mono (le_max_right k₁ k₂)) (hk₂ i)
    have hv0 : (fun i => (v i : Kamb)) ≠ 0 :=
      fun h0 => hv (funext fun i => Subtype.ext (congrFun h0 i))
    have hpeq : projEq (semiVec (ρInf k₁ u) (fun i => (v i).1) (fun i => (v i).2))
        (fun i => (v i).1) :=
      (semiToPGammaL_eq_iff (ρInf k₁ u) v v hv hv).mp hfix
    rw [(hρInf_ext (le_max_left k₁ k₂) u).semiVec_eq hvN] at hpeq
    exact (chain N).2.free (inlFGLe (hr_mono (le_max_left k₁ k₂)) u)
      (fun h1 => hu1 (inlFGLe_injective _ (h1.trans (map_one _).symm)))
      (fun i => (v i).1) hvN hv0 hpeq
  -- Transitivity of `G` from `p₀ = [e0Vec m]`
  let e0K : Fin (m + 1) → Ksub := fun i => ⟨e0Vec m i, e0Vec_mem m Ksub i⟩
  have he0K_ne : e0K ≠ 0 := fun h0 =>
    e0Vec_ne_zero m (funext fun i => congrArg Subtype.val (congrFun h0 i))
  let p₀ : PG m Ksub := Projectivization.mk Ksub e0K he0K_ne
  have hG_trans : ∀ q : PG m Ksub, ∃ g : G, g • p₀ = q := by
    intro q
    let w := q.rep
    have hw : w ≠ 0 := q.rep_nonzero
    rw [← Projectivization.mk_rep q]
    have hw0 : (fun i => (w i : Kamb)) ≠ 0 :=
      fun h0 => hw (funext fun i => Subtype.ext (congrFun h0 i))
    obtain ⟨a, ha⟩ := henum_surj ⟨fun i => (w i : Kamb), hw0⟩
    obtain ⟨k₀, hk₀⟩ := hvec_stage w
    let k := Nat.pair a k₀
    have hk_unpair : k.unpair.1 = a := by simp [k]
    have hk₀_le : k₀ ≤ k := le_trans (Nat.right_le_pair a k₀) le_rfl
    have hw_k : ∀ i, (w i : Kamb) ∈ LSub (chain k).2.X :=
      fun i => LSub_mono (hX_mono hk₀_le) (hk₀ i)
    have hwa : (enumVec k.unpair.1).1 = fun i => (w i : Kamb) := by rw [hk_unpair, ha]
    by_cases horb : ∃ u : FG (chain k).1,
        projEq (semiVec ((chain k).2.ρ u) (e0Vec m) (e0Vec_mem m _)) (fun i => (w i : Kamb))
    · obtain ⟨u, hu⟩ := horb
      refine ⟨⟨φInf k u, (hmem_G _).mpr ⟨k, u, rfl⟩⟩, ?_⟩
      refine (semiToPGammaL_eq_iff (ρInf k u) e0K w he0K_ne hw).mpr ?_
      have heq := (hρInf_ext (le_refl k) u).semiVec_eq (e0Vec_mem m (LSub (chain k).2.X))
      have hid : inlFGLe (hr_mono (le_refl k)) u = u := by
        rw [inlFGLe_refl]; rfl
      rw [hid] at heq
      change projEq (semiVec (ρInf k u) (e0Vec m) _) (fun i => (w i).1)
      rwa [heq]
    · push Not at horb
      have hcond : (∀ i, (enumVec k.unpair.1).1 i ∈ LSub (chain k).2.X) ∧
          (∀ u : FG (chain k).1,
            ¬ projEq (semiVec ((chain k).2.ρ u) (e0Vec m) (e0Vec_mem m _))
              (enumVec k.unpair.1).1) := by
        rw [hwa]; exact ⟨hw_k, horb⟩
      have hc_eq : chain (k + 1) =
          ⟨(chain k).1 + 1,
            (extendStage hm (chain k).2 (enumVec k.unpair.1).1 (enumVec k.unpair.1).2
              hcond.1 hcond.2).choose⟩ := by
        change nextPack k (chain k) = _
        dsimp only [nextPack]; rw [dif_pos hcond]
      have hhit : ∃ u : FG (chain (k + 1)).1,
          projEq (semiVec ((chain (k + 1)).2.ρ u) (e0Vec m) (e0Vec_mem m _))
            (fun i => (w i : Kamb)) := by
        have hspec := (extendStage hm (chain k).2 (enumVec k.unpair.1).1 (enumVec k.unpair.1).2
          hcond.1 hcond.2).choose_spec.2
        have hspec' : projEq (semiVec
            (((extendStage hm (chain k).2 (enumVec k.unpair.1).1 (enumVec k.unpair.1).2
              hcond.1 hcond.2).choose).ρ (FreeGroup.of (Fin.last (chain k).1)))
            (e0Vec m) (e0Vec_mem m _)) (fun i => (w i : Kamb)) := by
          rcases hspec with ⟨c, hc, hcw⟩
          exact ⟨c, hc, hcw.trans hwa⟩
        have aux : ∀ pk : Σ r, Stage m r,
            pk = ⟨(chain k).1 + 1,
              (extendStage hm (chain k).2 (enumVec k.unpair.1).1 (enumVec k.unpair.1).2
                hcond.1 hcond.2).choose⟩ →
            ∃ u : FG pk.1,
              projEq (semiVec (pk.2.ρ u) (e0Vec m) (e0Vec_mem m _)) (fun i => (w i : Kamb)) := by
          rintro _ rfl; exact ⟨FreeGroup.of (Fin.last (chain k).1), hspec'⟩
        exact aux (chain (k + 1)) hc_eq
      obtain ⟨u, hu⟩ := hhit
      refine ⟨⟨φInf (k + 1) u, (hmem_G _).mpr ⟨k + 1, u, rfl⟩⟩, ?_⟩
      refine (semiToPGammaL_eq_iff (ρInf (k + 1) u) e0K w he0K_ne hw).mpr ?_
      have heq := (hρInf_ext (le_refl (k + 1)) u).semiVec_eq
        (e0Vec_mem m (LSub (chain (k + 1)).2.X))
      have hid : inlFGLe (hr_mono (le_refl (k + 1))) u = u := by
        rw [inlFGLe_refl]; rfl
      rw [hid] at heq
      change projEq (semiVec (ρInf (k + 1) u) (e0Vec m) _) (fun i => (w i).1)
      rwa [heq]
  -- Sharp transitivity = transitivity from `p₀` + freeness!
  refine ⟨Ksub, inferInstance, inferInstance, inferInstance, G, fun p q => ?_⟩
  obtain ⟨gp, hgp⟩ := hG_trans p
  obtain ⟨gq, hgq⟩ := hG_trans q
  refine ⟨gq * gp⁻¹, ?_, fun g hg => ?_⟩
  · change (gq * gp⁻¹) • p = q
    rw [mul_smul, ← hgq]; congr 1
    exact inv_smul_eq_iff.mpr hgp.symm
  · by_contra hne
    have hfix : (g⁻¹ * (gq * gp⁻¹)) • p = p := by
      rw [mul_smul, mul_smul, show gp⁻¹ • p = p₀ from inv_smul_eq_iff.mpr hgp.symm, hgq]
      exact inv_smul_eq_iff.mpr hg.symm
    have hne1 : g⁻¹ * (gq * gp⁻¹) ≠ 1 := fun h1 => hne (inv_mul_eq_one.mp h1)
    exact hG_free _ hne1 p hfix

end Mo509040Glue

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509040.main) := by
  rintro ⟨m, hm, hfirst | hsecond⟩
  · obtain ⟨K, hFK, hCK, hAK, G, hsharp⟩ := Mo509040Glue.exists_sharply_transitive_acf0 hm
    exact @hfirst (AlgebraicClosure ℚ) _ _ _
      (Mo509040PartA.noSharplyTransitive_algClosure_rat hm) K hFK hCK hAK G hsharp
  · obtain ⟨K, hFK, hCK, hAK, G, hsharp⟩ := Mo509040Glue.exists_sharply_transitive_acf0 hm
    obtain ⟨C, hC⟩ := @hsecond (AlgebraicClosure ℚ) _ _ _
      ⟨3, Mo509040PartA.freeSubgroupsBoundedBy_algClosure_rat hm⟩ K hFK hCK hAK
    let _ : Field K := hFK
    let _ : CharZero K := hCK
    let _ : IsAlgClosed K := hAK
    have hlt : Cardinal.mk G < (C : Cardinal) :=
      hC G (Mo509040PartA.actsFreely_of_actsSharplyTransitively hsharp)
    have : Infinite (OMA.S_mo_509040.PG m K) := Mo509040PartA.pg_infinite hm K
    let p₀ : OMA.S_mo_509040.PG m K :=
      Projectivization.mk K (fun i : Fin (m + 1) => if i = 0 then (1 : K) else 0) (fun h =>
        (one_ne_zero (α := K)) (by simpa using congrFun h 0))
    have hinf : Cardinal.aleph0 ≤ Cardinal.mk G := by
      rw [Mo509040PartA.cardinal_eq_of_actsSharplyTransitively hsharp p₀]
      exact Cardinal.aleph0_le_mk _
    exact not_lt_of_ge (le_trans (Cardinal.natCast_lt_aleph0 (n := C)).le hinf) hlt

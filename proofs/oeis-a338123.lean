import OMAStatements.S_oeis_a338123
import Mathlib


namespace A338123CJ

open Polynomial Complex

private lemma isIntegral_of_pow_eq_one {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : z ^ N = 1) :
    IsIntegral ℚ z := by
  refine ⟨X ^ N - 1, monic_X_pow_sub_C _ hN.ne', ?_⟩
  simp [hz]

private lemma aeval_cyclotomic_eq_zero {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) :
    aeval ζ (cyclotomic N ℚ) = 0 := by
  have h1 : (cyclotomic N ℂ).eval ζ = 0 := hζ.isRoot_cyclotomic hN
  rw [← Polynomial.map_cyclotomic N (algebraMap ℚ ℂ), Polynomial.eval_map, ← Polynomial.aeval_def] at h1
  exact h1

private lemma minpoly_eq_cyclotomic_rat {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) :
    minpoly ℚ ζ = cyclotomic N ℚ := by
  exact (minpoly.eq_of_irreducible_of_monic (cyclotomic.irreducible_rat hN)
    (aeval_cyclotomic_eq_zero hN hζ) (cyclotomic.monic N ℚ)).symm

private lemma adjoin_finrank_cyclotomic {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) = N.totient := by
  rw [IntermediateField.adjoin.finrank (isIntegral_of_pow_eq_one hN hζ.pow_eq_one),
    minpoly_eq_cyclotomic_rat hN hζ, natDegree_cyclotomic]

private lemma isPrimitiveRoot_pow_left {a b : ℕ} (ha : 0 < a) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (a * b)) : IsPrimitiveRoot (ζ ^ a) b := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by rw [← pow_mul, hζ.pow_eq_one], fun l hl => ?_⟩
  rw [← pow_mul] at hl
  exact Nat.dvd_of_mul_dvd_mul_left ha ((hζ.pow_eq_one_iff_dvd _).mp hl)

private lemma pow_mem_span_totient {K : Type*} [Field K] [Algebra ℚ K]
    {M : ℕ} (hM : 0 < M) {ξ : K} (hξ : aeval ξ (cyclotomic M ℚ) = 0) (s : ℕ) :
    ξ ^ s ∈ Submodule.span ℚ (Set.range (fun j : Fin M.totient => ξ ^ j.val)) := by
  set P := cyclotomic M ℚ
  have hmon : P.Monic := cyclotomic.monic M ℚ
  have hdeg : P.natDegree = M.totient := natDegree_cyclotomic M ℚ
  have hpos : 0 < P.natDegree := by rw [hdeg]; exact Nat.totient_pos.mpr hM
  set R := (X ^ s : Polynomial ℚ) %ₘ P
  have hdiv : (X ^ s : Polynomial ℚ) = P * ((X ^ s : Polynomial ℚ) /ₘ P) + R := by
    have h := modByMonic_add_div (X ^ s : Polynomial ℚ) P
    rw [add_comm] at h
    exact h.symm
  have hval : ξ ^ s = aeval ξ R := by
    have h1 := congrArg (aeval ξ) hdiv
    simp only [map_add, map_mul, map_pow, aeval_X, hξ, zero_mul, zero_add] at h1
    exact h1
  have hRlt : R.natDegree < M.totient := by
    rw [← hdeg]
    exact natDegree_modByMonic_lt (X ^ s) hmon (by
      intro h0
      have hdeg0 : P.natDegree = 0 := by rw [h0]; exact natDegree_one
      omega)
  rw [hval, R.as_sum_range' M.totient hRlt]
  simp only [map_sum]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hj' : j < M.totient := Finset.mem_range.mp hj
  rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj'⟩, rfl⟩)

private lemma aeval_sub_eq_zero {ζ : ℂ} {M : ℕ} (hM : 0 < M)
    (z : IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) (hz : IsPrimitiveRoot (z : ℂ) M) :
    aeval z (cyclotomic M ℚ) = 0 := by
  apply Subtype.ext
  let emb : IntermediateField.adjoin ℚ ({ζ} : Set ℂ) →ₐ[ℚ] ℂ :=
    IntermediateField.val _
  have h1 : emb (aeval z (cyclotomic M ℚ)) = aeval (emb z) (cyclotomic M ℚ) :=
    (Polynomial.aeval_algHom_apply emb z (cyclotomic M ℚ)).symm
  change emb (aeval z (cyclotomic M ℚ)) = 0
  rw [h1]
  exact aeval_cyclotomic_eq_zero hM hz

private lemma sum_pow_prime_eq_zero {K : Type*} [Field K]
    {p : ℕ} {ω : K} (hpow : ω ^ p = 1) (hne : ω ≠ 1) :
    ∑ r ∈ Finset.range p, ω ^ r = 0 := by
  have hmul : (ω - 1) * ∑ r ∈ Finset.range p, ω ^ r = 0 := by
    rw [mul_comm, geom_sum_mul, hpow, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

private lemma span_from_pow {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (S : Submodule ℚ (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)))
    (hpow : ∀ k : ℕ, (⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩ :
        IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) ^ k ∈ S) :
    ⊤ ≤ S := by
  let hpb := IntermediateField.adjoin.powerBasis (isIntegral_of_pow_eq_one hN hζ.pow_eq_one)
  intro x _
  have hx : x ∈ Submodule.span ℚ (Set.range hpb.basis) := by
    rw [hpb.basis.span_eq]; trivial
  clear ‹x ∈ ⊤›
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩
    rw [hpb.basis_eq_pow i]
    have hgen : hpb.gen = ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩ :=
      IntermediateField.adjoin.powerBasis_gen (isIntegral_of_pow_eq_one hN hζ.pow_eq_one)
    rw [hgen]
    exact hpow i.val
  | zero => exact S.zero_mem
  | add x y _ _ hx hy => exact S.add_mem hx hy
  | smul c x _ hx => exact S.smul_mem c hx

private lemma vanish_cosets_of_dvd {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hdvd : p ∣ M)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (p * M))
    (a : Fin p → Fin M → ℚ)
    (hsum : ∑ r : Fin p, (∑ j : Fin M, (a r j : ℂ) * (ζ ^ p) ^ j.val) * ζ ^ r.val = 0) :
    ∀ r : Fin p, ∑ j : Fin M, (a r j : ℂ) * (ζ ^ p) ^ j.val = 0 := by
  have hN : 0 < p * M := Nat.mul_pos hp.pos hM
  let K := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  let z : K := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  let ξ : K := z ^ p
  have hξ_prim : IsPrimitiveRoot (ξ : ℂ) M := isPrimitiveRoot_pow_left hp.pos hζ
  have hξ_cyc : aeval ξ (cyclotomic M ℚ) = 0 := aeval_sub_eq_zero hM ξ hξ_prim
  let b : Fin M.totient × Fin p → K := fun ⟨j, r⟩ => ξ ^ j.val * z ^ r.val
  have hspan : ⊤ ≤ Submodule.span ℚ (Set.range b) := by
    apply span_from_pow hN hζ
    intro k
    have hk : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
    change z ^ k ∈ _
    rw [hk, pow_add, pow_mul]
    change ξ ^ (k / p) * z ^ (k % p) ∈ _
    have h1 := pow_mem_span_totient hM hξ_cyc (k / p)
    generalize ξ ^ (k / p) = y at h1 ⊢
    induction h1 using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      exact Submodule.subset_span ⟨⟨j, ⟨k % p, Nat.mod_lt k hp.pos⟩⟩, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  have hcard : Fintype.card (Fin M.totient × Fin p) = Module.finrank ℚ K := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, adjoin_finrank_cyclotomic hN hζ,
      Nat.totient_mul_of_prime_of_dvd hp hdvd, mul_comm]
  have hli : LinearIndependent ℚ b :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan hcard
  have hAr_mem : ∀ r : Fin p,
      (∑ j : Fin M, a r j • ξ ^ j.val) ∈ Submodule.span ℚ (Set.range (fun j : Fin M.totient => ξ ^ j.val)) := by
    intro r
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (pow_mem_span_totient hM hξ_cyc j.val)
  choose c' hc' using fun r : Fin p => (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hAr_mem r)
  have hsumK : ∑ r : Fin p, (∑ j : Fin M, a r j • ξ ^ j.val) * z ^ r.val = 0 := by
    apply Subtype.ext
    push_cast
    convert hsum using 1
    apply Finset.sum_congr rfl
    intro r _
    congr 1
  have hsum_b : ∑ x : Fin M.totient × Fin p, c' x.2 x.1 • b x = 0 := by
    rw [Fintype.sum_prod_type_right]
    convert hsumK using 1
    apply Finset.sum_congr rfl
    intro r _
    rw [← hc' r, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp [b]
  have hzero := Fintype.linearIndependent_iff.mp hli (fun x => c' x.2 x.1) hsum_b
  intro r
  have hK0 : ∑ j : Fin M, a r j • ξ ^ j.val = 0 := by
    rw [← hc' r]
    apply Finset.sum_eq_zero
    intro j _
    rw [hzero ⟨j, r⟩, zero_smul]
  have hC0 := congrArg (Subtype.val : K → ℂ) hK0
  push_cast at hC0
  convert hC0 using 1
  apply Finset.sum_congr rfl
  intro j _
  simp [Algebra.smul_def, ξ, z]

private lemma bezout_nat {p M : ℕ} (hp : 0 < p) (hM : 0 < M) (hcop : Nat.Coprime p M) :
    ∃ u v : ℕ, (p * u + M * v) % (p * M) = 1 % (p * M) := by
  have hNpos : (0 : ℤ) < (p * M : ℤ) := by positivity
  have hab := Int.gcd_eq_gcd_ab (p : ℤ) (M : ℤ)
  rw [Int.gcd_natCast_natCast, show Nat.gcd p M = 1 from hcop, Nat.cast_one] at hab
  set u0 : ℤ := Int.gcdA (p : ℤ) (M : ℤ)
  set v0 : ℤ := Int.gcdB (p : ℤ) (M : ℤ)
  set u : ℕ := Int.toNat ((u0 % (p * M : ℤ) + (p * M : ℤ)) % (p * M : ℤ))
  set v : ℕ := Int.toNat ((v0 % (p * M : ℤ) + (p * M : ℤ)) % (p * M : ℤ))
  refine ⟨u, v, ?_⟩
  have huZ : (u : ℤ) ≡ u0 [ZMOD (p * M : ℤ)] := by
    have hnn : 0 ≤ (u0 % (p * M : ℤ) + (p * M : ℤ)) % (p * M : ℤ) := Int.emod_nonneg _ hNpos.ne'
    rw [Int.toNat_of_nonneg hnn]
    exact (Int.mod_modEq _ _).trans ((Int.ModEq.add_right _ (Int.mod_modEq _ _)).trans
      (by rw [Int.ModEq]; simp))
  have hvZ : (v : ℤ) ≡ v0 [ZMOD (p * M : ℤ)] := by
    have hnn : 0 ≤ (v0 % (p * M : ℤ) + (p * M : ℤ)) % (p * M : ℤ) := Int.emod_nonneg _ hNpos.ne'
    rw [Int.toNat_of_nonneg hnn]
    exact (Int.mod_modEq _ _).trans ((Int.ModEq.add_right _ (Int.mod_modEq _ _)).trans
      (by rw [Int.ModEq]; simp))
  have hcomb : ((p * u + M * v : ℕ) : ℤ) ≡ 1 [ZMOD (p * M : ℤ)] := by
    push_cast
    have h1 := (huZ.mul_left (p : ℤ)).add (hvZ.mul_left (M : ℤ))
    rw [← hab] at h1
    exact h1
  exact_mod_cast Int.ModEq.eq hcomb

private lemma equal_cosets_of_not_dvd {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hndvd : ¬ p ∣ M)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (p * M))
    (a : Fin p → Fin M → ℚ)
    (hsum : ∑ r : Fin p, (∑ j : Fin M, (a r j : ℂ) * (ζ ^ p) ^ j.val) * (ζ ^ M) ^ r.val = 0) :
    ∀ r : Fin p, ∑ j : Fin M, (a r j : ℂ) * (ζ ^ p) ^ j.val =
      ∑ j : Fin M, (a ⟨0, hp.pos⟩ j : ℂ) * (ζ ^ p) ^ j.val := by
  have hN : 0 < p * M := Nat.mul_pos hp.pos hM
  have hcop : Nat.Coprime p M := hp.coprime_iff_not_dvd.mpr hndvd
  let K := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  let z : K := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  let ξ : K := z ^ p
  let ω : K := z ^ M
  have hξ_prim : IsPrimitiveRoot (ξ : ℂ) M := isPrimitiveRoot_pow_left hp.pos hζ
  have hω_prim : IsPrimitiveRoot (ω : ℂ) p :=
    isPrimitiveRoot_pow_left hM (by rw [mul_comm]; exact hζ)
  have hξ_cyc : aeval ξ (cyclotomic M ℚ) = 0 := aeval_sub_eq_zero hM ξ hξ_prim
  have hω_pow : ω ^ p = 1 := by apply Subtype.ext; exact hω_prim.pow_eq_one
  have hω_ne1 : ω ≠ 1 := by
    intro h
    have h1 : (ω : ℂ) = 1 := congrArg Subtype.val h
    have h2 := hω_prim.pow_eq_one_iff_dvd 1
    rw [pow_one] at h2
    have := Nat.le_of_dvd Nat.one_pos (h2.mp h1)
    have := hp.two_le
    omega
  have hω_sum : ∑ r ∈ Finset.range p, ω ^ r = 0 := sum_pow_prime_eq_zero hω_pow hω_ne1
  have hω_one : (1 : K) = - ∑ r : Fin (p - 1), ω ^ (r.val + 1) := by
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
    have h1 : ∑ r ∈ Finset.range p, ω ^ r = 1 + ∑ r : Fin (p - 1), ω ^ (r.val + 1) := by
      conv_lhs => rw [hp1, Finset.sum_range_succ']
      rw [pow_zero, add_comm]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range]
    rw [h1] at hω_sum
    exact eq_neg_of_add_eq_zero_left hω_sum
  let b : Fin M.totient × Fin (p - 1) → K := fun ⟨j, r⟩ => ξ ^ j.val * ω ^ (r.val + 1)
  have hspan : ⊤ ≤ Submodule.span ℚ (Set.range b) := by
    have hmul_in : ∀ s t : ℕ, ξ ^ s * ω ^ t ∈ Submodule.span ℚ (Set.range b) := by
      intro s t
      have ht : ω ^ t = ω ^ (t % p) := by
        conv_lhs => rw [← Nat.div_add_mod t p, pow_add, pow_mul, hω_pow, one_pow, one_mul]
      rw [ht]
      have h1 := pow_mem_span_totient hM hξ_cyc s
      generalize ξ ^ s = y at h1 ⊢
      by_cases h0 : t % p = 0
      · rw [h0, pow_zero, mul_one, ← mul_one y, hω_one, mul_neg, Finset.mul_sum]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun r _ => ?_)
        induction h1 using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨j, rfl⟩
          exact Submodule.subset_span ⟨⟨j, r⟩, rfl⟩
        | zero => simp
        | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
        | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
      · have hlt : t % p < p := Nat.mod_lt t hp.pos
        have hr : t % p - 1 < p - 1 := by omega
        have heq : t % p = (t % p - 1) + 1 := by omega
        rw [heq]
        induction h1 using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨j, rfl⟩
          exact Submodule.subset_span ⟨⟨j, ⟨t % p - 1, hr⟩⟩, rfl⟩
        | zero => simp
        | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
        | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
    obtain ⟨u, v, huv⟩ := bezout_nat hp.pos hM hcop
    have hzv : z = ξ ^ u * ω ^ v := by
      apply Subtype.ext
      change ζ = (ζ ^ p) ^ u * (ζ ^ M) ^ v
      rw [← pow_mul, ← pow_mul, ← pow_add]
      have hzN : ζ ^ (p * M) = 1 := hζ.pow_eq_one
      have h1 : ζ ^ (p * u + M * v) = ζ ^ ((p * u + M * v) % (p * M)) := by
        conv_lhs => rw [← Nat.div_add_mod (p * u + M * v) (p * M), pow_add, pow_mul, hzN, one_pow, one_mul]
      have h2 : ζ ^ 1 = ζ ^ (1 % (p * M)) := by
        conv_lhs => rw [← Nat.div_add_mod 1 (p * M), pow_add, pow_mul, hzN, one_pow, one_mul]
      rw [h1, huv, ← h2, pow_one]
    apply span_from_pow hN hζ
    intro k
    change z ^ k ∈ _
    rw [hzv, mul_pow, ← pow_mul ξ, ← pow_mul ω]
    exact hmul_in (u * k) (v * k)
  have hcard : Fintype.card (Fin M.totient × Fin (p - 1)) = Module.finrank ℚ K := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, adjoin_finrank_cyclotomic hN hζ,
      Nat.totient_mul hcop, Nat.totient_prime hp, mul_comm]
  have hli : LinearIndependent ℚ b :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan hcard
  let A : Fin p → K := fun r => ∑ j : Fin M, a r j • ξ ^ j.val
  have hD_mem : ∀ r : Fin (p - 1),
      A ⟨r.val + 1, by omega⟩ - A ⟨0, hp.pos⟩ ∈ Submodule.span ℚ (Set.range (fun j : Fin M.totient => ξ ^ j.val)) := by
    intro r
    exact Submodule.sub_mem _
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (pow_mem_span_totient hM hξ_cyc j.val))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (pow_mem_span_totient hM hξ_cyc j.val))
  choose c' hc' using fun r : Fin (p - 1) => (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hD_mem r)
  have hsumK : ∑ r : Fin p, A r * ω ^ r.val = 0 := by
    apply Subtype.ext
    push_cast
    convert hsum using 1
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    dsimp only [A]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    simp [Algebra.smul_def, ξ, z]
  have hsum_diff : ∑ r : Fin (p - 1), (A ⟨r.val + 1, by omega⟩ - A ⟨0, hp.pos⟩) * ω ^ (r.val + 1) = 0 := by
    have hA0 : A ⟨0, hp.pos⟩ * ∑ r : Fin p, ω ^ r.val = 0 := by
      rw [Fin.sum_univ_eq_sum_range, hω_sum, mul_zero]
    have hsub : ∑ r : Fin p, (A r - A ⟨0, hp.pos⟩) * ω ^ r.val = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumK, hA0, sub_zero]
    have hsplit : ∑ r : Fin p, (A r - A ⟨0, hp.pos⟩) * ω ^ r.val =
        ∑ r : Fin (p - 1), (A ⟨r.val + 1, by omega⟩ - A ⟨0, hp.pos⟩) * ω ^ (r.val + 1) := by
      let f : Fin p → K := fun r => (A r - A ⟨0, hp.pos⟩) * ω ^ r.val
      have hf0 : f ⟨0, hp.pos⟩ = 0 := by simp [f]
      have h1 : ∑ r : Fin p, f r = ∑ r ∈ Finset.univ.erase ⟨0, hp.pos⟩, f r := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hp.pos⟩), hf0, zero_add]
      rw [h1]
      refine (Finset.sum_bij (fun (r : Fin (p - 1)) _ => (⟨r.val + 1, by omega⟩ : Fin p))
        (fun r _ => Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩)
        (fun r1 _ r2 _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun r hr => ⟨⟨r.val - 1, by have hne := (Finset.mem_erase.mp hr).1; have h0 : r.val ≠ 0 := fun h => hne (Fin.ext h); omega⟩,
          Finset.mem_univ _, Fin.ext (by have hne := (Finset.mem_erase.mp hr).1; have h0 : r.val ≠ 0 := fun h => hne (Fin.ext h); dsimp; omega)⟩)
        (fun r _ => rfl)).symm
    rw [← hsplit]; exact hsub
  have hsum_b : ∑ x : Fin M.totient × Fin (p - 1), c' x.2 x.1 • b x = 0 := by
    rw [Fintype.sum_prod_type_right]
    convert hsum_diff using 1
    apply Finset.sum_congr rfl
    intro r _
    rw [← hc' r, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp [b]
  have hzero := Fintype.linearIndependent_iff.mp hli (fun x => c' x.2 x.1) hsum_b
  intro r
  by_cases hr0 : r.val = 0
  · have : r = ⟨0, hp.pos⟩ := Fin.ext hr0
    rw [this]
  · have hlt : r.val - 1 < p - 1 := by omega
    have hK0 : A ⟨(r.val - 1) + 1, by omega⟩ - A ⟨0, hp.pos⟩ = 0 := by
      rw [← hc' ⟨r.val - 1, hlt⟩]
      apply Finset.sum_eq_zero
      intro j _
      rw [hzero ⟨j, ⟨r.val - 1, hlt⟩⟩, zero_smul]
    have hreq : (⟨(r.val - 1) + 1, by omega⟩ : Fin p) = r := Fin.ext (by dsimp; omega)
    rw [hreq, sub_eq_zero] at hK0
    have hC := congrArg (Subtype.val : K → ℂ) hK0
    dsimp only [A] at hC
    push_cast at hC
    convert hC using 1 <;>
    · apply Finset.sum_congr rfl; intro j _; simp [Algebra.smul_def, ξ, z]

/-- Conway-Jones Lemma 1: for a minimal vanishing rational linear combination of roots of unity
    containing `1`, the least common order `N` is squarefree and every prime dividing `N` is
    at most `S.card`. -/
theorem conway_jones_minimal {S : Finset ℂ} (h1 : (1 : ℂ) ∈ S)
    (hroots : ∀ z ∈ S, ∃ m : ℕ, 0 < m ∧ z ^ m = 1)
    (c : ℂ → ℚ)
    (hsum : ∑ z ∈ S, (c z : ℂ) * z = 0)
    (hmin : ∀ T ⊂ S, T.Nonempty → ∑ z ∈ T, (c z : ℂ) * z ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ (∀ z ∈ S, z ^ N = 1) ∧
      (∀ p : ℕ, p.Prime → ¬ p * p ∣ N) ∧
      (∀ p : ℕ, p.Prime → p ∣ N → p ≤ S.card) := by
  classical
  have hex : ∃ N : ℕ, 0 < N ∧ ∀ z ∈ S, z ^ N = 1 := by
    choose m hmpos hmpow using fun z : S => hroots z.1 z.2
    refine ⟨∏ z : S, m z, Finset.prod_pos fun z _ => hmpos z, ?_⟩
    intro z hz
    have hdvd : m ⟨z, hz⟩ ∣ ∏ w : S, m w := Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨z, hz⟩ : S))
    rcases hdvd with ⟨k, hk⟩
    rw [hk, pow_mul, hmpow ⟨z, hz⟩, one_pow]
  let N := Nat.find hex
  have hNspec := Nat.find_spec hex
  have hNpos : 0 < N := hNspec.1
  have : NeZero N := ⟨hNpos.ne'⟩
  have hNpow : ∀ z ∈ S, z ^ N = 1 := hNspec.2
  have hNmin : ∀ M < N, 0 < M → ∃ z ∈ S, z ^ M ≠ 1 := by
    intro M hMN hMpos
    by_contra hall
    push Not at hall
    exact Nat.find_min hex hMN ⟨hMpos, hall⟩
  let ζ : ℂ := cexp (2 * Real.pi * I / N)
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hNpos.ne'
  have hpow_ex : ∀ z ∈ S, ∃ k < N, z = ζ ^ k := by
    intro z hz
    obtain ⟨k, hklt, hk⟩ := hζ.eq_pow_of_pow_eq_one (hNpow z hz)
    exact ⟨k, hklt, hk.symm⟩
  choose k hklt hk_eq using fun z : S => hpow_ex z.1 z.2
  have hsqf : ∀ p : ℕ, p.Prime → ¬ p * p ∣ N := by
    intro p hp hpp
    rcases hpp with ⟨d, hd⟩
    set M := p * d
    have hNM : N = p * M := by rw [hd]; ring
    have hMpos : 0 < M := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at hNM; omega
    have hpdvdM : p ∣ M := ⟨d, rfl⟩
    have hζ' : IsPrimitiveRoot ζ (p * M) := by rw [← hNM]; exact hζ
    let a : Fin p → Fin M → ℚ := fun r j =>
      ∑ z ∈ S.attach.filter (fun z => k z % p = r.val ∧ k z / p = j.val), c z.1
    have hsum_a : ∑ r : Fin p, (∑ j : Fin M, (a r j : ℂ) * (ζ ^ p) ^ j.val) * ζ ^ r.val = 0 := by
      have hrew : ∑ r : Fin p, (∑ j : Fin M, (a r j : ℂ) * (ζ ^ p) ^ j.val) * ζ ^ r.val =
          ∑ z ∈ S, (c z : ℂ) * z := by
        simp_rw [Finset.sum_mul]
        rw [← Fintype.sum_prod_type']
        have hstep : ∀ x : Fin p × Fin M,
            (a x.1 x.2 : ℂ) * (ζ ^ p) ^ x.2.val * ζ ^ x.1.val =
            ∑ z ∈ S.attach.filter (fun z => k z % p = x.1.val ∧ k z / p = x.2.val), (c z.1 : ℂ) * z.1 := by
          intro x
          simp only [a, Rat.cast_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro z hz
          have hzf := (Finset.mem_filter.mp hz).2
          rw [mul_assoc, ← pow_mul, ← pow_add, hk_eq z]
          congr 2
          rw [← hzf.1, ← hzf.2, Nat.div_add_mod]
        simp_rw [hstep]
        rw [← Finset.sum_biUnion]
        · have hunion : (Finset.univ : Finset (Fin p × Fin M)).biUnion
              (fun x => S.attach.filter (fun z => k z % p = x.1.val ∧ k z / p = x.2.val)) = S.attach := by
            ext z
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
              Finset.mem_attach, true_and, iff_true]
            refine ⟨⟨⟨k z % p, Nat.mod_lt _ hp.pos⟩, ⟨k z / p, ?_⟩⟩, rfl, rfl⟩
            have hlt := hklt z
            rw [hNM] at hlt
            exact Nat.div_lt_of_lt_mul hlt
          rw [hunion, Finset.sum_attach S (fun z => (c z : ℂ) * z)]
        · intro x _ y _ hxy
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro z hzx hzy
          have h1 := (Finset.mem_filter.mp hzx).2
          have h2 := (Finset.mem_filter.mp hzy).2
          apply hxy
          ext <;> omega
      rw [hrew, hsum]
    have hvan := vanish_cosets_of_dvd hp hMpos hpdvdM hζ' a hsum_a
    let S0 : Finset ℂ := (S.attach.filter (fun z => k z % p = 0)).image Subtype.val
    have hS0_sub : S0 ⊆ S := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩; exact w.2
    have h1_mem : (1 : ℂ) ∈ S0 := by
      refine Finset.mem_image.mpr ⟨⟨1, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
      have h1eq : ζ ^ (k ⟨1, h1⟩) = 1 := (hk_eq ⟨1, h1⟩).symm
      have hdvdN : N ∣ k ⟨1, h1⟩ := (hζ.pow_eq_one_iff_dvd _).mp h1eq
      have hk0 : k ⟨1, h1⟩ = 0 := Nat.eq_zero_of_dvd_of_lt hdvdN (hklt ⟨1, h1⟩)
      simp [hk0]
    have hS0_ne : S0 ≠ S := by
      intro hEq
      have hMlt : M < N := by rw [hNM]; have := hp.two_le; nlinarith
      obtain ⟨z, hzS, hzpow⟩ := hNmin M hMlt hMpos
      have hzS0 : z ∈ S0 := hEq ▸ hzS
      rcases Finset.mem_image.mp hzS0 with ⟨w, hw, rfl⟩
      have hw0 : k w % p = 0 := (Finset.mem_filter.mp hw).2
      have hpow1 : w.1 ^ M = 1 := by
        rw [hk_eq w, ← pow_mul]
        have hd : N ∣ k w * M := by
          rw [hNM]
          rcases Nat.dvd_of_mod_eq_zero hw0 with ⟨q, hq⟩
          exact ⟨q, by rw [hq]; ring⟩
        exact (hζ.pow_eq_one_iff_dvd _).mpr hd
      exact hzpow hpow1
    have hS0_sum : ∑ z ∈ S0, (c z : ℂ) * z = 0 := by
      have hinj : Set.InjOn (Subtype.val : S → ℂ) (S.attach.filter (fun z => k z % p = 0)) :=
        fun _ _ _ _ h => Subtype.ext h
      rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      have h0 := hvan ⟨0, hp.pos⟩
      rw [← h0]
      have hstep : ∀ j : Fin M,
          (a ⟨0, hp.pos⟩ j : ℂ) * (ζ ^ p) ^ j.val =
          ∑ z ∈ S.attach.filter (fun z => k z % p = 0 ∧ k z / p = j.val), (c z.1 : ℂ) * z.1 := by
        intro j
        simp only [a, Rat.cast_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro z hz
        have hzf := (Finset.mem_filter.mp hz).2
        rw [← pow_mul, hk_eq z]
        congr 2
        rw [← hzf.2]
        have := Nat.div_add_mod (k z) p
        omega
      simp_rw [hstep]
      rw [← Finset.sum_biUnion]
      · congr 1
        ext z
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_attach, true_and]
        constructor
        · intro h0z
          have hlt := hklt z
          rw [hNM] at hlt
          exact ⟨⟨k z / p, Nat.div_lt_of_lt_mul hlt⟩, h0z, rfl⟩
        · rintro ⟨_, h0z, _⟩; exact h0z
      · intro j1 _ j2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro z h1z h2z
        have := (Finset.mem_filter.mp h1z).2.2
        have := (Finset.mem_filter.mp h2z).2.2
        exact hne (Fin.ext (by omega))
    exact hmin S0 (Finset.ssubset_iff_subset_ne.mpr ⟨hS0_sub, hS0_ne⟩) ⟨1, h1_mem⟩ hS0_sum
  have hple : ∀ p : ℕ, p.Prime → p ∣ N → p ≤ S.card := by
    intro p hp hpN
    rcases hpN with ⟨M, hNM⟩
    have hMpos : 0 < M := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at hNM; omega
    have hndvd : ¬ p ∣ M := by
      intro hpm
      rcases hpm with ⟨d, hd⟩
      exact hsqf p hp ⟨d, by rw [hNM, hd]; ring⟩
    have hcop : Nat.Coprime p M := hp.coprime_iff_not_dvd.mpr hndvd
    have hζ' : IsPrimitiveRoot ζ (p * M) := by rw [← hNM]; exact hζ
    obtain ⟨u, v, huv⟩ := bezout_nat hp.pos hMpos hcop
    let rfn : S → Fin p := fun z => ⟨(v * k z) % p, Nat.mod_lt _ hp.pos⟩
    let sfn : S → Fin M := fun z => ⟨(u * k z) % M, Nat.mod_lt _ hMpos⟩
    have hdecomp : ∀ z : S, z.1 = (ζ ^ p) ^ (sfn z).val * (ζ ^ M) ^ (rfn z).val := by
      intro z
      rw [hk_eq z, ← pow_mul, ← pow_mul, ← pow_add]
      have hzN : ζ ^ (p * M) = 1 := hζ'.pow_eq_one
      have hcong : (p * (sfn z).val + M * (rfn z).val) % (p * M) = k z % (p * M) := by
        have h1 : (p * ((u * k z) % M)) % (p * M) = (p * (u * k z)) % (p * M) := by
          rw [Nat.mul_mod_mul_left, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.mul_mod_mul_left]
        have h2 : (M * ((v * k z) % p)) % (p * M) = (M * (v * k z)) % (p * M) := by
          rw [mul_comm p M, Nat.mul_mod_mul_left, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.mul_mod_mul_left]
        have h3 : (p * (sfn z).val + M * (rfn z).val) % (p * M) =
            ((p * u + M * v) * k z) % (p * M) := by
          rw [Nat.add_mod, h1, h2, ← Nat.add_mod]
          congr 1; ring
        rw [h3, Nat.mul_mod, huv, ← Nat.mul_mod, one_mul]
      have hL : ζ ^ (p * (sfn z).val + M * (rfn z).val) =
          ζ ^ ((p * (sfn z).val + M * (rfn z).val) % (p * M)) := by
        conv_lhs => rw [← Nat.div_add_mod (p * (sfn z).val + M * (rfn z).val) (p * M),
          pow_add, pow_mul, hzN, one_pow, one_mul]
      have hR : ζ ^ k z = ζ ^ (k z % (p * M)) := by
        conv_lhs => rw [← Nat.div_add_mod (k z) (p * M), pow_add, pow_mul, hzN, one_pow, one_mul]
      rw [hL, hR, hcong]
    let a : Fin p → Fin M → ℚ := fun r j =>
      ∑ z ∈ S.attach.filter (fun z => rfn z = r ∧ sfn z = j), c z.1
    have hsum_a : ∑ r : Fin p, (∑ j : Fin M, (a r j : ℂ) * (ζ ^ p) ^ j.val) * (ζ ^ M) ^ r.val = 0 := by
      have hrew : ∑ r : Fin p, (∑ j : Fin M, (a r j : ℂ) * (ζ ^ p) ^ j.val) * (ζ ^ M) ^ r.val =
          ∑ z ∈ S, (c z : ℂ) * z := by
        simp_rw [Finset.sum_mul]
        rw [← Fintype.sum_prod_type']
        have hstep : ∀ x : Fin p × Fin M,
            (a x.1 x.2 : ℂ) * (ζ ^ p) ^ x.2.val * (ζ ^ M) ^ x.1.val =
            ∑ z ∈ S.attach.filter (fun z => rfn z = x.1 ∧ sfn z = x.2), (c z.1 : ℂ) * z.1 := by
          intro x
          simp only [a, Rat.cast_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro z hz
          have hzf := (Finset.mem_filter.mp hz).2
          rw [mul_assoc, ← hzf.1, ← hzf.2, ← hdecomp z]
        simp_rw [hstep]
        rw [← Finset.sum_biUnion]
        · have hunion : (Finset.univ : Finset (Fin p × Fin M)).biUnion
              (fun x => S.attach.filter (fun z => rfn z = x.1 ∧ sfn z = x.2)) = S.attach := by
            ext z
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
              Finset.mem_attach, true_and, iff_true]
            exact ⟨⟨rfn z, sfn z⟩, rfl, rfl⟩
          rw [hunion, Finset.sum_attach S (fun z => (c z : ℂ) * z)]
        · intro x _ y _ hxy
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro z hzx hzy
          have h1 := (Finset.mem_filter.mp hzx).2
          have h2 := (Finset.mem_filter.mp hzy).2
          exact hxy (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
      rw [hrew, hsum]
    have heq_cos := equal_cosets_of_not_dvd hp hMpos hndvd hζ' a hsum_a
    have hS0_ne0 : ∑ j : Fin M, (a ⟨0, hp.pos⟩ j : ℂ) * (ζ ^ p) ^ j.val ≠ 0 := by
      intro hzero0
      let S0 : Finset ℂ := (S.attach.filter (fun z => rfn z = ⟨0, hp.pos⟩)).image Subtype.val
      have hS0_sub : S0 ⊆ S := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩; exact w.2
      have h1_mem : (1 : ℂ) ∈ S0 := by
        refine Finset.mem_image.mpr ⟨⟨1, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
        have h1eq : ζ ^ (k ⟨1, h1⟩) = 1 := (hk_eq ⟨1, h1⟩).symm
        have hdvdN : N ∣ k ⟨1, h1⟩ := (hζ.pow_eq_one_iff_dvd _).mp h1eq
        have hk0 : k ⟨1, h1⟩ = 0 := Nat.eq_zero_of_dvd_of_lt hdvdN (hklt ⟨1, h1⟩)
        exact Fin.ext (by simp [rfn, hk0])
      have hS0_ne : S0 ≠ S := by
        intro hEq
        have hMlt : M < N := by rw [hNM]; have := hp.two_le; nlinarith
        obtain ⟨z, hzS, hzpow⟩ := hNmin M hMlt hMpos
        have hzS0 : z ∈ S0 := hEq ▸ hzS
        rcases Finset.mem_image.mp hzS0 with ⟨w, hw, rfl⟩
        have hwr0 : (rfn w).val = 0 := congrArg Fin.val (Finset.mem_filter.mp hw).2
        have hpow1 : w.1 ^ M = 1 := by
          rw [hdecomp w, hwr0, pow_zero, mul_one, ← pow_mul, ← pow_mul,
            show p * ((sfn w).val * M) = (p * M) * (sfn w).val by ring, pow_mul,
            hζ'.pow_eq_one, one_pow]
        exact hzpow hpow1
      have hS0_sum : ∑ z ∈ S0, (c z : ℂ) * z = 0 := by
        have hinj : Set.InjOn (Subtype.val : S → ℂ) (S.attach.filter (fun z => rfn z = ⟨0, hp.pos⟩)) :=
          fun _ _ _ _ h => Subtype.ext h
        rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
        rw [← hzero0]
        have hstep : ∀ j : Fin M,
            (a ⟨0, hp.pos⟩ j : ℂ) * (ζ ^ p) ^ j.val =
            ∑ z ∈ S.attach.filter (fun z => rfn z = ⟨0, hp.pos⟩ ∧ sfn z = j), (c z.1 : ℂ) * z.1 := by
          intro j
          simp only [a, Rat.cast_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro z hz
          have hzf := (Finset.mem_filter.mp hz).2
          have hdec := hdecomp z
          rw [hzf.1, hzf.2, pow_zero, mul_one] at hdec
          rw [← hdec]
        simp_rw [hstep]
        rw [← Finset.sum_biUnion]
        · congr 1
          ext z
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
            Finset.mem_attach, true_and]
          exact ⟨fun h => ⟨sfn z, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
        · intro j1 _ j2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro z h1z h2z
          exact hne ((Finset.mem_filter.mp h1z).2.2.symm.trans (Finset.mem_filter.mp h2z).2.2)
      exact hmin S0 (Finset.ssubset_iff_subset_ne.mpr ⟨hS0_sub, hS0_ne⟩) ⟨1, h1_mem⟩ hS0_sum
    have hsurj : ∀ r : Fin p, ∃ z : S, rfn z = r := by
      intro r
      by_contra hnone
      push Not at hnone
      have ha0 : ∀ j : Fin M, a r j = 0 := by
        intro j
        apply Finset.sum_eq_zero
        intro z hz
        exact absurd (Finset.mem_filter.mp hz).2.1 (hnone z)
      have hzero_r : ∑ j : Fin M, (a r j : ℂ) * (ζ ^ p) ^ j.val = 0 := by
        apply Finset.sum_eq_zero; intro j _; simp [ha0 j]
      rw [heq_cos r] at hzero_r
      exact hS0_ne0 hzero_r
    choose g hg using hsurj
    have hinj_g : Function.Injective g := by
      intro r1 r2 hEq
      rw [← hg r1, ← hg r2, hEq]
    have hcard := Fintype.card_le_of_injective g hinj_g
    simpa using hcard
  exact ⟨N, hNpos, hNpow, hsqf, hple⟩

/-- Corollary: if `S.card ≤ 6`, every element of `S` is a 30th root of unity. -/
theorem conway_jones_le6 {S : Finset ℂ} (h1 : (1 : ℂ) ∈ S) (hcard : S.card ≤ 6)
    (hroots : ∀ z ∈ S, ∃ m : ℕ, 0 < m ∧ z ^ m = 1)
    (c : ℂ → ℚ)
    (hsum : ∑ z ∈ S, (c z : ℂ) * z = 0)
    (hmin : ∀ T ⊂ S, T.Nonempty → ∑ z ∈ T, (c z : ℂ) * z ≠ 0) :
    ∀ z ∈ S, z ^ 30 = 1 := by
  obtain ⟨N, hNpos, hNpow, hsqf, hple⟩ := conway_jones_minimal h1 hroots c hsum hmin
  have hNdvd : N ∣ 30 := by
    -- Every prime factor of N is in {2, 3, 5} and N is squarefree.
    have hstep : ∀ n : ℕ, 0 < n → (∀ p, p.Prime → ¬ p * p ∣ n) → (∀ p, p.Prime → p ∣ n → p ≤ 6) →
        n ∣ 30 := by
      intro n hn hsq hpl
      -- Strip factors of 2, 3, 5; whatever remains has no prime factor <= 6, hence is 1!
      have hdiv2 : n / (Nat.gcd n 30) = 1 := by
        set g := Nat.gcd n 30
        set q := n / g
        have hqpos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n 30)) (Nat.gcd_pos_of_pos_left 30 hn)
        by_contra hq1
        have hq2 : 2 ≤ q := by omega
        obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
        have hqg : g * q = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n 30)
        have hpn : p ∣ n := dvd_trans hpq ⟨g, by rw [mul_comm, hqg]⟩
        have hple6 : p ≤ 6 := hpl p hp hpn
        have hp30 : p ∣ 30 := by
          have : p = 2 ∨ p = 3 ∨ p = 5 := by
            have := hp.two_le
            interval_cases p <;> norm_num at hp <;> omega
          rcases this with rfl | rfl | rfl <;> norm_num
        have hpg : p ∣ g := Nat.dvd_gcd hpn hp30
        have hpp : p * p ∣ n := by
          rcases hpg with ⟨a, ha⟩
          rcases hpq with ⟨b, hb⟩
          exact ⟨a * b, by rw [← hqg, ha, hb]; ring⟩
        exact hsq p hp hpp
      have h1 : Nat.gcd n 30 * (n / Nat.gcd n 30) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n 30)
      rw [hdiv2, mul_one] at h1
      rw [← h1]
      exact Nat.gcd_dvd_right n 30
    exact hstep N hNpos hsqf (fun p hp hpn => le_trans (hple p hp hpn) hcard)
  intro z hz
  rcases hNdvd with ⟨k, hk⟩
  rw [hk, pow_mul, hNpow z hz, one_pow]

/-! ### Part 1B: Exact classification of `sin x + sin y + sin z = 0` for rational multiples of `π` -/

private lemma cexp_I_mul_eq_one_iff (θ : ℝ) :
    cexp (I * (θ : ℂ)) = 1 ↔ ∃ k : ℤ, θ = 2 * Real.pi * k := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : I * (θ : ℂ) = I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) := by
      push_cast; rw [hk]; ring
    have h2 : (θ : ℂ) = ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) := mul_left_cancel₀ I_ne_zero h1
    exact_mod_cast h2
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast; ring

private lemma normSq_cexp_I_real (θ : ℝ) : Complex.normSq (cexp (I * (θ : ℂ))) = 1 := by
  rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

private lemma unit_sum_three_eq_zero {w1 w2 w3 : ℂ}
    (h1 : Complex.normSq w1 = 1) (h2 : Complex.normSq w2 = 1) (h3 : Complex.normSq w3 = 1)
    (hsum : w1 + w2 + w3 = 0) :
    (w2 / w1) ^ 3 = 1 ∧ (w3 / w1) ^ 3 = 1 ∧ w2 ≠ w1 ∧ w3 ≠ w1 ∧ w2 ≠ w3 := by
  have hw1 : w1 ≠ 0 := by intro h; rw [h, map_zero] at h1; norm_num at h1
  set u := w2 / w1
  set v := w3 / w1
  have hu_ns : Complex.normSq u = 1 := by simp [u, map_div₀, h1, h2]
  have hv_ns : Complex.normSq v = 1 := by simp [v, map_div₀, h1, h3]
  have huv : 1 + u + v = 0 := by
    have : w1 * (1 + u + v) = 0 := by
      simp only [u, v, mul_add, mul_one, mul_div_cancel₀ _ hw1, hsum]
    exact (mul_eq_zero.mp this).resolve_left hw1
  have hveq : v = -(1 + u) := eq_neg_of_add_eq_zero_right huv
  have hu_re : u.re = -1 / 2 := by
    have hns1 : u.re * u.re + u.im * u.im = 1 := by simpa [Complex.normSq_apply] using hu_ns
    have hns2 : (-(1 + u.re)) * (-(1 + u.re)) + (-u.im) * (-u.im) = 1 := by
      have := hv_ns; rw [hveq, Complex.normSq_apply] at this; simpa using this
    linarith
  have hv_re : v.re = -1 / 2 := by rw [hveq]; simp [hu_re]; ring
  have hu_im_sq : u.im * u.im = 3 / 4 := by
    have hns1 : u.re * u.re + u.im * u.im = 1 := by simpa [Complex.normSq_apply] using hu_ns
    rw [hu_re] at hns1; linarith
  have hv_im : v.im = -u.im := by rw [hveq]; simp
  have hu_quad : u ^ 2 + u + 1 = 0 := by
    apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
      rw [hu_re, hu_im_sq]; ring
    · simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
      rw [hu_re]; ring
  have hv_quad : v ^ 2 + v + 1 = 0 := by
    apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
      rw [hv_re, hv_im, neg_mul_neg, hu_im_sq]; ring
    · simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
      rw [hv_re]; ring
  have hu3 : u ^ 3 = 1 := by
    have : u ^ 3 - 1 = (u - 1) * (u ^ 2 + u + 1) := by ring
    rw [hu_quad, mul_zero] at this; exact sub_eq_zero.mp this
  have hv3 : v ^ 3 = 1 := by
    have : v ^ 3 - 1 = (v - 1) * (v ^ 2 + v + 1) := by ring
    rw [hv_quad, mul_zero] at this; exact sub_eq_zero.mp this
  refine ⟨hu3, hv3, ?_, ?_, ?_⟩
  · intro heq; have : u = 1 := by simp [u, heq, hw1]
    have := congrArg Complex.re this; rw [hu_re] at this; norm_num at this
  · intro heq; have : v = 1 := by simp [v, heq, hw1]
    have := congrArg Complex.re this; rw [hv_re] at this; norm_num at this
  · intro heq; have : u = v := by simp [u, v, heq]
    have := congrArg Complex.im this; rw [hv_im] at this
    have : u.im = 0 := by linarith
    rw [this] at hu_im_sq; norm_num at hu_im_sq

private lemma cexp_diff_cube_eq_one {n : ℕ} (hn : 0 < n) (d : ℤ)
    (h3 : (cexp (I * (((Real.pi * (d : ℝ) / (n : ℝ)) : ℝ) : ℂ))) ^ 3 = 1)
    (hne : cexp (I * (((Real.pi * (d : ℝ) / (n : ℝ)) : ℝ) : ℂ)) ≠ 1) :
    (3 * d) % (6 * (n : ℤ)) = 2 * n ∨ (3 * d) % (6 * (n : ℤ)) = 4 * n := by
  rw [← Complex.exp_nat_mul] at h3
  have h3' : cexp (I * (((3 * (d : ℝ) * Real.pi / (n : ℝ)) : ℝ) : ℂ)) = 1 := by
    convert h3 using 2; push_cast; ring
  obtain ⟨k, hk⟩ := (cexp_I_mul_eq_one_iff _).mp h3'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h3dR : 3 * (d : ℝ) = 2 * (n : ℝ) * (k : ℝ) := by
    have hmul := congrArg (· * (n : ℝ)) hk
    field_simp [hnR] at hmul
    linarith
  have h3d : 3 * d = 2 * (n : ℤ) * k := by exact_mod_cast h3dR
  have hk3 : k % 3 ≠ 0 := by
    intro hk0
    rcases Int.dvd_of_emod_eq_zero hk0 with ⟨m, rfl⟩
    have hd : d = 2 * (n : ℤ) * m := by linarith
    apply hne
    rw [cexp_I_mul_eq_one_iff]
    refine ⟨m, ?_⟩
    rw [hd]; push_cast; field_simp [hnR]
  have hkm : k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hkm with h1 | h2
  · left
    have hk_eq : k = 3 * (k / 3) + 1 := by omega
    rw [h3d, hk_eq, show 2 * (n : ℤ) * (3 * (k / 3) + 1) = 2 * n + (6 * n) * (k / 3) by ring,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  · right
    have hk_eq : k = 3 * (k / 3) + 2 := by omega
    rw [h3d, hk_eq, show 2 * (n : ℤ) * (3 * (k / 3) + 2) = 4 * n + (6 * n) * (k / 3) by ring,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

private lemma sin_rat_eq_zero_iff {n : ℕ} (hn : 0 < n) (a : ℤ) :
    Real.sin (2 * Real.pi * (a : ℝ) / (n : ℝ)) = 0 ↔ (n : ℤ) ∣ 2 * a := by
  rw [Real.sin_eq_zero_iff]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : (k : ℝ) * (n : ℝ) = 2 * (a : ℝ) := by
      have := congrArg (· * (n : ℝ)) hk
      field_simp [hnR] at this
      linarith
    have h3 : (k : ℤ) * (n : ℤ) = 2 * a := by exact_mod_cast h1
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2 : 2 * (a : ℝ) = (n : ℝ) * (k : ℝ) := by exact_mod_cast hk
    field_simp [hnR]; linarith

theorem sin_sum_three_classification {n : ℕ} (hn : 0 < n) (a b c : ℤ)
    (h : Real.sin (2 * Real.pi * (a : ℝ) / (n : ℝ)) +
         Real.sin (2 * Real.pi * (b : ℝ) / (n : ℝ)) +
         Real.sin (2 * Real.pi * (c : ℝ) / (n : ℝ)) = 0) :
    (n : ℤ) ∣ 2 * a ∨ (n : ℤ) ∣ 2 * b ∨ (n : ℤ) ∣ 2 * c ∨
    (∃ (s0 s1 s2 : Bool),
      let angB : Bool → ℤ → ℤ := fun s t => if s then (n : ℤ) - 2 * t else 2 * t
      ((3 * (angB s1 b - angB s0 a)) % (6 * (n : ℤ)) = 2 * n ∧
       (3 * (angB s2 c - angB s0 a)) % (6 * (n : ℤ)) = 4 * n) ∨
      ((3 * (angB s1 b - angB s0 a)) % (6 * (n : ℤ)) = 4 * n ∧
       (3 * (angB s2 c - angB s0 a)) % (6 * (n : ℤ)) = 2 * n)) ∨
    ((n : ℤ) ∣ 60 * a ∧ (n : ℤ) ∣ 60 * b ∧ (n : ℤ) ∣ 60 * c) := by
  classical
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let ang : Fin 6 → ℤ := ![2 * a, (n : ℤ) - 2 * a, 2 * b, (n : ℤ) - 2 * b, 2 * c, (n : ℤ) - 2 * c]
  let u : Fin 6 → ℂ := fun k => cexp (I * (((Real.pi * (ang k : ℝ) / (n : ℝ)) : ℝ) : ℂ))
  have hu_ns : ∀ k : Fin 6, Complex.normSq (u k) = 1 := fun k => normSq_cexp_I_real _
  have hu_ne0 : ∀ k : Fin 6, u k ≠ 0 := fun k => Complex.exp_ne_zero _
  have hu_pow2n : ∀ k : Fin 6, (u k) ^ (2 * n) = 1 := by
    intro k
    rw [show (u k) ^ (2 * n) = cexp (I * (((2 * Real.pi * (ang k : ℝ)) : ℝ) : ℂ)) by
      simp only [u, ← Complex.exp_nat_mul]; congr 1; push_cast; field_simp [hnC]]
    exact (cexp_I_mul_eq_one_iff _).mpr ⟨ang k, rfl⟩
  have hpair_sin : ∀ t : ℤ,
      cexp (I * (((Real.pi * ((2 * t : ℤ) : ℝ) / (n : ℝ)) : ℝ) : ℂ)) +
      cexp (I * (((Real.pi * (((n : ℤ) - 2 * t : ℤ) : ℝ) / (n : ℝ)) : ℝ) : ℂ)) =
      2 * I * (Real.sin (2 * Real.pi * (t : ℝ) / (n : ℝ)) : ℂ) := by
    intro t
    have h1 : Real.pi * ((2 * t : ℤ) : ℝ) / (n : ℝ) = 2 * Real.pi * (t : ℝ) / (n : ℝ) := by
      push_cast; ring
    have h2 : Real.pi * (((n : ℤ) - 2 * t : ℤ) : ℝ) / (n : ℝ) =
        Real.pi - 2 * Real.pi * (t : ℝ) / (n : ℝ) := by
      push_cast; field_simp [hnR]
    rw [h1, h2]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, mul_comm I]
      rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub]
      ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, mul_comm I]
      rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub]
      ring
  have hsum_u : ∑ k : Fin 6, u k = 0 := by
    rw [Fin.sum_univ_six]
    have ha : u 0 + u 1 = 2 * I * (Real.sin (2 * Real.pi * (a : ℝ) / (n : ℝ)) : ℂ) := hpair_sin a
    have hb : u 2 + u 3 = 2 * I * (Real.sin (2 * Real.pi * (b : ℝ) / (n : ℝ)) : ℂ) := hpair_sin b
    have hc : u 4 + u 5 = 2 * I * (Real.sin (2 * Real.pi * (c : ℝ) / (n : ℝ)) : ℂ) := hpair_sin c
    have htot : u 0 + u 1 + (u 2 + u 3) + (u 4 + u 5) =
        2 * I * ((Real.sin (2 * Real.pi * (a : ℝ) / (n : ℝ)) +
                  Real.sin (2 * Real.pi * (b : ℝ) / (n : ℝ)) +
                  Real.sin (2 * Real.pi * (c : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
      rw [ha, hb, hc]; push_cast; ring
    calc u 0 + u 1 + u 2 + u 3 + u 4 + u 5
        = u 0 + u 1 + (u 2 + u 3) + (u 4 + u 5) := by ring
      _ = 2 * I * ((0 : ℝ) : ℂ) := by rw [htot, h]
      _ = 0 := by simp
  have hdiv : ∀ i j : Fin 6, u j / u i = cexp (I * (((Real.pi * ((ang j - ang i : ℤ) : ℝ) / (n : ℝ)) : ℝ) : ℂ)) := by
    intro i j
    simp only [u, ← Complex.exp_sub]
    congr 1; push_cast; ring
  have hpair_zero : ∀ i j : Fin 6, i ≠ j → u i + u j = 0 →
      (n : ℤ) ∣ 2 * a ∨ (n : ℤ) ∣ 2 * b ∨ (n : ℤ) ∣ 2 * c := by
    have hu_im : ∀ k : Fin 6, (u k).im =
        if k.val < 2 then Real.sin (2 * Real.pi * (a : ℝ) / (n : ℝ))
        else if k.val < 4 then Real.sin (2 * Real.pi * (b : ℝ) / (n : ℝ))
        else Real.sin (2 * Real.pi * (c : ℝ) / (n : ℝ)) := by
      intro k
      have hre : ∀ t : ℤ,
          (cexp (I * (((Real.pi * ((2 * t : ℤ) : ℝ) / (n : ℝ)) : ℝ) : ℂ))).im =
            Real.sin (2 * Real.pi * (t : ℝ) / (n : ℝ)) ∧
          (cexp (I * (((Real.pi * (((n : ℤ) - 2 * t : ℤ) : ℝ) / (n : ℝ)) : ℝ) : ℂ))).im =
            Real.sin (2 * Real.pi * (t : ℝ) / (n : ℝ)) := by
        intro t
        have h1 : Real.pi * ((2 * t : ℤ) : ℝ) / (n : ℝ) = 2 * Real.pi * (t : ℝ) / (n : ℝ) := by
          push_cast; ring
        have h2 : Real.pi * (((n : ℤ) - 2 * t : ℤ) : ℝ) / (n : ℝ) =
            Real.pi - 2 * Real.pi * (t : ℝ) / (n : ℝ) := by
          push_cast; field_simp [hnR]
        constructor
        · rw [h1, mul_comm I, Complex.exp_ofReal_mul_I_im]
        · rw [h2, mul_comm I, Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub]
      fin_cases k
      · exact (hre a).1
      · exact (hre a).2
      · exact (hre b).1
      · exact (hre b).2
      · exact (hre c).1
      · exact (hre c).2
    intro i j _ h0
    have him := congrArg Complex.im h0
    rw [Complex.add_im, Complex.zero_im, hu_im i, hu_im j] at him
    rw [← sin_rat_eq_zero_iff hn a, ← sin_rat_eq_zero_iff hn b, ← sin_rat_eq_zero_iff hn c]
    by_cases hi2 : i.val < 2 <;> by_cases hi4 : i.val < 4 <;>
    by_cases hj2 : j.val < 2 <;> by_cases hj4 : j.val < 4 <;>
    simp only [hi2, hi4, hj2, hj4, ↓reduceIte] at him <;>
    first | (left; linarith) | (right; left; linarith) | (right; right; linarith)
  -- Pick a minimal nonempty subset A of Fin 6 with ∑ k ∈ A, u k = 0
  have hexA : ∃ A : Finset (Fin 6), A.Nonempty ∧ ∑ k ∈ A, u k = 0 :=
    ⟨Finset.univ, Finset.univ_nonempty, hsum_u⟩
  let P_sub : Finset (Fin 6) → Prop := fun A => A.Nonempty ∧ ∑ k ∈ A, u k = 0
  have hex_card : ∃ m : ℕ, ∃ A : Finset (Fin 6), A.card = m ∧ P_sub A :=
    ⟨6, Finset.univ, by simp, Finset.univ_nonempty, hsum_u⟩
  let m := Nat.find hex_card
  obtain ⟨A, hAcard, hAne, hAsum⟩ := Nat.find_spec hex_card
  have hAmin : ∀ B : Finset (Fin 6), B.Nonempty → ∑ k ∈ B, u k = 0 → A.card ≤ B.card := by
    intro B hBne hBsum
    rw [hAcard]
    exact Nat.find_min' hex_card ⟨B, rfl, hBne, hBsum⟩
  have hAcard_ge2 : 2 ≤ A.card := by
    by_contra hlt
    have h1 : A.card = 1 := by have := Finset.card_pos.mpr hAne; omega
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.sum_singleton] at hAsum
    exact hu_ne0 k hAsum
  have hAcard_le6 : A.card ≤ 6 := le_trans (Finset.card_le_univ A) (by simp)
  have hcomp_sum : ∑ k ∈ Aᶜ, u k = 0 := by
    have htot := Finset.sum_add_sum_compl A u
    rw [hAsum, zero_add, hsum_u] at htot
    exact htot
  -- If A.card ∈ {2, 4}, we get a 2-element vanishing subset
  by_cases h2 : A.card = 2 ∨ A.card = 4
  · have hpair : ∃ B : Finset (Fin 6), B.card = 2 ∧ ∑ k ∈ B, u k = 0 := by
      rcases h2 with h2 | h4
      · exact ⟨A, h2, hAsum⟩
      · refine ⟨Aᶜ, ?_, hcomp_sum⟩
        rw [Finset.card_compl, Fintype.card_fin, h4]
    rcases hpair with ⟨B, hB2, hBsum⟩
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hB2
    rw [Finset.sum_pair hij] at hBsum
    rcases hpair_zero i j hij hBsum with ha | hb | hc
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (Or.inl hc))
  -- A.card cannot be 5 (complement has size 1)
  have hne5 : A.card ≠ 5 := by
    intro h5
    have hc1 : Aᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, h5]
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc1
    rw [hk, Finset.sum_singleton] at hcomp_sum
    exact hu_ne0 k hcomp_sum
  -- So A.card = 3 or A.card = 6!
  have h36 : A.card = 3 ∨ A.card = 6 := by omega
  rcases h36 with h3 | h6
  · -- Case A.card = 3: equilateral triangle!
    obtain ⟨i, j, l, hij, hil, hjl, hAeq⟩ := Finset.card_eq_three.mp h3
    have htri : u i + u j + u l = 0 := by
      rw [hAeq, Finset.sum_insert (by simp [hij, hil]), Finset.sum_pair hjl] at hAsum
      linear_combination hAsum
    have h3c : Aᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, h3]
    obtain ⟨i', j', l', hij', hil', hjl', hAceq⟩ := Finset.card_eq_three.mp h3c
    have htri' : u i' + u j' + u l' = 0 := by
      rw [hAceq, Finset.sum_insert (by simp [hij', hil']), Finset.sum_pair hjl'] at hcomp_sum
      linear_combination hcomp_sum
    -- Check whether A picks one from each of {0,1}, {2,3}, {4,5}
    by_cases hsplit :
        ((0 ∈ A ∧ 1 ∉ A) ∨ (1 ∈ A ∧ 0 ∉ A)) ∧
        ((2 ∈ A ∧ 3 ∉ A) ∨ (3 ∈ A ∧ 2 ∉ A)) ∧
        ((4 ∈ A ∧ 5 ∉ A) ∨ (5 ∈ A ∧ 4 ∉ A))
    · -- Clean 3+3 split: pick s0, s1, s2!
      right; right; right; left
      let s0 : Bool := decide (1 ∈ A)
      let s1 : Bool := decide (3 ∈ A)
      let s2 : Bool := decide (5 ∈ A)
      refine ⟨s0, s1, s2, ?_⟩
      let k0 : Fin 6 := if s0 then 1 else 0
      let k1 : Fin 6 := if s1 then 3 else 2
      let k2 : Fin 6 := if s2 then 5 else 4
      have hk0 : k0 ∈ A := by rcases hsplit.1 with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> simp [k0, s0, h0, h1]
      have hk1 : k1 ∈ A := by rcases hsplit.2.1 with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> simp [k1, s1, h0, h1]
      have hk2 : k2 ∈ A := by rcases hsplit.2.2 with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> simp [k2, s2, h0, h1]
      have h01 : k0 ≠ k1 := by dsimp only [k0, k1]; split_ifs <;> decide
      have h02 : k0 ≠ k2 := by dsimp only [k0, k2]; split_ifs <;> decide
      have h12 : k1 ≠ k2 := by dsimp only [k1, k2]; split_ifs <;> decide
      have hA3 : A = {k0, k1, k2} := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          have hsub : ({k0, k1, k2} : Finset (Fin 6)) ⊆ A := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> assumption
          have hcard3 : ({k0, k1, k2} : Finset (Fin 6)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
                Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
          have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
          rw [heq]; exact hx
        · rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
              Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton, h3]
      have hsum3 : u k0 + u k1 + u k2 = 0 := by
        rw [hA3, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12] at hAsum
        linear_combination hAsum
      obtain ⟨hcube1, hcube2, hne1, hne2, hne12⟩ :=
        unit_sum_three_eq_zero (hu_ns k0) (hu_ns k1) (hu_ns k2) hsum3
      have hne1' : u k1 / u k0 ≠ 1 := by
        intro heq; exact hne1 ((div_eq_one_iff_eq (hu_ne0 k0)).mp heq)
      have hne2' : u k2 / u k0 ≠ 1 := by
        intro heq; exact hne2 ((div_eq_one_iff_eq (hu_ne0 k0)).mp heq)
      rw [hdiv k0 k1] at hcube1 hne1'
      rw [hdiv k0 k2] at hcube2 hne2'
      have hd1 := cexp_diff_cube_eq_one hn (ang k1 - ang k0) hcube1 hne1'
      have hd2 := cexp_diff_cube_eq_one hn (ang k2 - ang k0) hcube2 hne2'
      have hang0 : ang k0 = (if s0 then (n : ℤ) - 2 * a else 2 * a) := by dsimp only [k0]; cases s0 <;> rfl
      have hang1 : ang k1 = (if s1 then (n : ℤ) - 2 * b else 2 * b) := by dsimp only [k1]; cases s1 <;> rfl
      have hang2 : ang k2 = (if s2 then (n : ℤ) - 2 * c else 2 * c) := by dsimp only [k2]; cases s2 <;> rfl
      rw [hang0, hang1] at hd1
      rw [hang0, hang2] at hd2
      have hdiff_ne : (3 * (ang k1 - ang k0)) % (6 * (n : ℤ)) ≠ (3 * (ang k2 - ang k0)) % (6 * (n : ℤ)) := by
        intro heq
        have hdvd6 : (6 * (n : ℤ)) ∣ 3 * (ang k1 - ang k2) := by
          have : 3 * (ang k1 - ang k0) - 3 * (ang k2 - ang k0) = 3 * (ang k1 - ang k2) := by ring
          rw [← this]
          have hmod : 3 * (ang k2 - ang k0) ≡ 3 * (ang k1 - ang k0) [ZMOD (6 * (n : ℤ))] := heq.symm
          exact Int.ModEq.dvd hmod
        rcases hdvd6 with ⟨m, hm⟩
        have hdiff2 : ang k1 - ang k2 = 2 * (n : ℤ) * m := by linarith
        apply hne12
        have : u k1 / u k2 = 1 := by
          rw [hdiv k2 k1, cexp_I_mul_eq_one_iff]
          refine ⟨m, ?_⟩
          rw [hdiff2]; push_cast; field_simp [hnR]
        exact (div_eq_one_iff_eq (hu_ne0 k2)).mp this
      rw [hang0, hang1, hang2] at hdiff_ne
      rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hdiff_ne
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) hdiff_ne
    · right; right; right; right
      have htri_cube : ∀ {x y z : Fin 6} {T : Finset (Fin 6)},
          T = {x, y, z} → u x + u y + u z = 0 →
          ∀ p ∈ T, ∀ q ∈ T, (u p / u q) ^ 3 = 1 := by
        intro x y z T hT hsumT p hp q hq
        obtain ⟨h1, h2, _, _, _⟩ := unit_sum_three_eq_zero (hu_ns x) (hu_ns y) (hu_ns z) hsumT
        have hrec : ∀ w : ℂ, w ^ 3 = 1 → (w⁻¹) ^ 3 = 1 := fun w hw => by rw [inv_pow, hw, inv_one]
        have hmul : ∀ w1 w2 : ℂ, w1 ^ 3 = 1 → w2 ^ 3 = 1 → (w1 / w2) ^ 3 = 1 := fun w1 w2 hw1 hw2 => by rw [div_pow, hw1, hw2, div_one]
        rw [hT] at hp hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq <;> rw [hp, hq]
        · rw [div_self (hu_ne0 x), one_pow]
        · have : u x / u y = (u y / u x)⁻¹ := by field_simp [hu_ne0 x, hu_ne0 y]
          rw [this]; exact hrec _ h1
        · have : u x / u z = (u z / u x)⁻¹ := by field_simp [hu_ne0 x, hu_ne0 z]
          rw [this]; exact hrec _ h2
        · exact h1
        · rw [div_self (hu_ne0 y), one_pow]
        · have : u y / u z = (u y / u x) / (u z / u x) := by field_simp [hu_ne0 x, hu_ne0 y, hu_ne0 z]
          rw [this]; exact hmul _ _ h1 h2
        · exact h2
        · have : u z / u y = (u z / u x) / (u y / u x) := by field_simp [hu_ne0 x, hu_ne0 y, hu_ne0 z]
          rw [this]; exact hmul _ _ h2 h1
        · rw [div_self (hu_ne0 z), one_pow]
      have hA_cube := htri_cube hAeq htri
      have hAc_cube := htri_cube hAceq htri'
      have hmul12 : ∀ p q : Fin 6, (u p / u q) ^ 3 = 1 → (n : ℤ) ∣ 3 * (ang p - ang q) := by
        intro p q hpq
        rw [hdiv q p, ← Complex.exp_nat_mul] at hpq
        have hpq' : cexp (I * (((3 * ((ang p - ang q : ℤ) : ℝ) * Real.pi / (n : ℝ)) : ℝ) : ℂ)) = 1 := by
          convert hpq using 2; push_cast; ring
        obtain ⟨k, hk⟩ := (cexp_I_mul_eq_one_iff _).mp hpq'
        have h1 : 3 * ((ang p - ang q : ℤ) : ℝ) = 2 * (n : ℝ) * (k : ℝ) := by
          have hm := congrArg (· * (n : ℝ)) hk
          field_simp [hnR] at hm
          linarith
        have hZ : 3 * (ang p - ang q) = 2 * (n : ℤ) * k := by exact_mod_cast h1
        exact ⟨2 * k, by linarith⟩
      have hdvd_of_same : ∀ p q : Fin 6, (p ∈ A ∧ q ∈ A) ∨ (p ∉ A ∧ q ∉ A) →
          (n : ℤ) ∣ 3 * (ang p - ang q) := by
        intro p q hpq
        rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · exact hmul12 p q (hA_cube p hp q hq)
        · exact hmul12 p q (hAc_cube p (Finset.mem_compl.mpr hp) q (Finset.mem_compl.mpr hq))
      have hdvd_pair : ∀ x : ℤ, ∀ p q : Fin 6, ang p = 2 * x → ang q = (n : ℤ) - 2 * x →
          ((p ∈ A ∧ q ∈ A) ∨ (p ∉ A ∧ q ∉ A)) → (n : ℤ) ∣ 12 * x := by
        intro x p q hp hq hsame
        have h1 := hdvd_of_same p q hsame
        rw [hp, hq] at h1
        rcases h1 with ⟨k, hk⟩
        exact ⟨k + 3, by linarith⟩
      have hdvd_link : ∀ x y : ℤ, ∀ p q : Fin 6,
          (ang p = 2 * x ∨ ang p = (n : ℤ) - 2 * x) →
          (ang q = 2 * y ∨ ang q = (n : ℤ) - 2 * y) →
          ((p ∈ A ∧ q ∈ A) ∨ (p ∉ A ∧ q ∉ A)) →
          (n : ℤ) ∣ 12 * x → (n : ℤ) ∣ 12 * y := by
        intro x y p q hp hq hsame hx
        have h1 := hdvd_of_same p q hsame
        rcases hx with ⟨kx, hkx⟩
        rcases h1 with ⟨k, hk⟩
        rcases hp with hp | hp <;> rcases hq with hq | hq <;> rw [hp, hq] at hk
        · exact ⟨kx - 2 * k, by linarith⟩
        · exact ⟨6 - kx + 2 * k, by linarith⟩
        · exact ⟨6 - kx - 2 * k, by linarith⟩
        · exact ⟨kx + 2 * k, by linarith⟩
      have hfrom_one : ∀ x y : ℤ, ∀ p0 q0 p1 q1 : Fin 6,
          ang p0 = 2 * x → ang q0 = (n : ℤ) - 2 * x →
          ang p1 = 2 * y → ang q1 = (n : ℤ) - 2 * y →
          (n : ℤ) ∣ 12 * x → (n : ℤ) ∣ 12 * y := by
        intro x y p0 q0 p1 q1 hp0 hq0 hp1 hq1 hx
        by_cases h1 : (p1 ∈ A ∧ q1 ∈ A) ∨ (p1 ∉ A ∧ q1 ∉ A)
        · exact hdvd_pair y p1 q1 hp1 hq1 h1
        · -- Then one of p1, q1 is on the same side as p0!
          by_cases hsp : p0 ∈ A
          · by_cases hp1A : p1 ∈ A
            · exact hdvd_link x y p0 p1 (Or.inl hp0) (Or.inl hp1) (Or.inl ⟨hsp, hp1A⟩) hx
            · have hq1A : q1 ∈ A := by by_contra h; exact h1 (Or.inr ⟨hp1A, h⟩)
              exact hdvd_link x y p0 q1 (Or.inl hp0) (Or.inr hq1) (Or.inl ⟨hsp, hq1A⟩) hx
          · by_cases hp1A : p1 ∈ A
            · have hq1nA : q1 ∉ A := fun h => h1 (Or.inl ⟨hp1A, h⟩)
              exact hdvd_link x y p0 q1 (Or.inl hp0) (Or.inr hq1) (Or.inr ⟨hsp, hq1nA⟩) hx
            · exact hdvd_link x y p0 p1 (Or.inl hp0) (Or.inl hp1) (Or.inr ⟨hsp, hp1A⟩) hx
      have hnot_same : ∀ p q : Fin 6, ¬ ((p ∈ A ∧ q ∈ A) ∨ (p ∉ A ∧ q ∉ A)) →
          (p ∈ A ∧ q ∉ A) ∨ (q ∈ A ∧ p ∉ A) := by
        intro p q hns
        by_cases hpA : p ∈ A
        · exact Or.inl ⟨hpA, fun hqA => hns (Or.inl ⟨hpA, hqA⟩)⟩
        · exact Or.inr ⟨by by_contra hqA; exact hns (Or.inr ⟨hpA, hqA⟩), hpA⟩
      have h12_all : (n : ℤ) ∣ 12 * a ∧ (n : ℤ) ∣ 12 * b ∧ (n : ℤ) ∣ 12 * c := by
        by_cases h01 : (0 ∈ A ∧ 1 ∈ A) ∨ (0 ∉ A ∧ 1 ∉ A)
        · have ha12 : (n : ℤ) ∣ 12 * a := hdvd_pair a 0 1 rfl rfl h01
          exact ⟨ha12, hfrom_one a b 0 1 2 3 rfl rfl rfl rfl ha12,
                       hfrom_one a c 0 1 4 5 rfl rfl rfl rfl ha12⟩
        · by_cases h23 : (2 ∈ A ∧ 3 ∈ A) ∨ (2 ∉ A ∧ 3 ∉ A)
          · have hb12 : (n : ℤ) ∣ 12 * b := hdvd_pair b 2 3 rfl rfl h23
            exact ⟨hfrom_one b a 2 3 0 1 rfl rfl rfl rfl hb12, hb12,
                   hfrom_one b c 2 3 4 5 rfl rfl rfl rfl hb12⟩
          · have h45 : (4 ∈ A ∧ 5 ∈ A) ∨ (4 ∉ A ∧ 5 ∉ A) := by
              by_contra h45'
              exact hsplit ⟨hnot_same 0 1 h01, hnot_same 2 3 h23, hnot_same 4 5 h45'⟩
            have hc12 : (n : ℤ) ∣ 12 * c := hdvd_pair c 4 5 rfl rfl h45
            exact ⟨hfrom_one c a 4 5 0 1 rfl rfl rfl rfl hc12,
                   hfrom_one c b 4 5 2 3 rfl rfl rfl rfl hc12, hc12⟩
      obtain ⟨⟨ka, hka⟩, ⟨kb, hkb⟩, ⟨kc, hkc⟩⟩ := h12_all
      exact ⟨⟨5 * ka, by linarith⟩, ⟨5 * kb, by linarith⟩, ⟨5 * kc, by linarith⟩⟩
  · -- Case A.card = 6: Fin 6 is minimal! Apply conway_jones_le6!
    right; right; right; right
    have hAuniv : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using h6)
    have hmin_univ : ∀ B : Finset (Fin 6), B.Nonempty → B ≠ Finset.univ → ∑ k ∈ B, u k ≠ 0 := by
      intro B hBne hBnu hBsum
      have hle := hAmin B hBne hBsum
      have hlt : B.card < 6 := by
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hBnu)
        simpa using this
      omega
    let v : Fin 6 → ℂ := fun k => u k / u 0
    let S : Finset ℂ := Finset.univ.image v
    let cw : ℂ → ℚ := fun z => ((Finset.univ.filter (fun k : Fin 6 => v k = z)).card : ℚ)
    have h1S : (1 : ℂ) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, div_self (hu_ne0 0)⟩
    have hScard : S.card ≤ 6 := le_trans Finset.card_image_le (by simp)
    have hSroots : ∀ z ∈ S, ∃ m : ℕ, 0 < m ∧ z ^ m = 1 := by
      intro z hz
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
      refine ⟨2 * n, by omega, ?_⟩
      simp only [v, div_pow, hu_pow2n, div_one]
    have hSsum : ∑ z ∈ S, (cw z : ℂ) * z = 0 := by
      have h1 : ∑ z ∈ S, (cw z : ℂ) * z = ∑ k : Fin 6, v k := by
        have hstep : ∀ z ∈ S, (cw z : ℂ) * z = ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => v k = z), v k := by
          intro z _
          rw [Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2), Finset.sum_const, nsmul_eq_mul]
          simp [cw]
        rw [Finset.sum_congr rfl hstep, ← Finset.sum_biUnion]
        · congr 1; ext k; simp [S]
        · intro z1 _ z2 _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro k h1k h2k
          exact hne ((Finset.mem_filter.mp h1k).2.symm.trans (Finset.mem_filter.mp h2k).2)
      rw [h1]
      simp only [v, ← Finset.sum_div, hsum_u, zero_div]
    have hSmin : ∀ T ⊂ S, T.Nonempty → ∑ z ∈ T, (cw z : ℂ) * z ≠ 0 := by
      intro T hTss hTne hTsum
      let B : Finset (Fin 6) := Finset.univ.filter (fun k => v k ∈ T)
      have hBne : B.Nonempty := by
        obtain ⟨z, hzT⟩ := hTne
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hTss.1 hzT)
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzT⟩⟩
      have hBnu : B ≠ Finset.univ := by
        intro hEq
        have hsub : S ⊆ T := by
          intro z hz
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
          have hkB : k ∈ B := hEq ▸ Finset.mem_univ k
          exact (Finset.mem_filter.mp hkB).2
        exact hTss.2 hsub
      have hBsum : ∑ k ∈ B, u k = 0 := by
        have hvsum : ∑ k ∈ B, v k = 0 := by
          rw [← hTsum]
          have hstep : ∀ z ∈ T, (cw z : ℂ) * z = ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => v k = z), v k := by
            intro z _
            rw [Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2), Finset.sum_const, nsmul_eq_mul]
            simp [cw]
          rw [Finset.sum_congr rfl hstep, ← Finset.sum_biUnion]
          · congr 1; ext k; simp [B]
          · intro z1 _ z2 _ hne
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro k h1k h2k
            exact hne ((Finset.mem_filter.mp h1k).2.symm.trans (Finset.mem_filter.mp h2k).2)
        have : (∑ k ∈ B, u k) / u 0 = 0 := by rw [Finset.sum_div]; exact hvsum
        exact (div_eq_zero_iff.mp this).resolve_right (hu_ne0 0)
      exact hmin_univ B hBne hBnu hBsum
    have h30 := conway_jones_le6 h1S hScard hSroots cw hSsum hSmin
    have hv30 : ∀ k : Fin 6, (v k) ^ 30 = 1 := fun k => h30 (v k) (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hpair30 : ∀ p q : Fin 6, (u p / u q) ^ 30 = 1 := by
      intro p q
      have : u p / u q = v p / v q := by simp [v, div_div_div_cancel_right₀ (hu_ne0 0)]
      rw [this, div_pow, hv30 p, hv30 q, div_one]
    have hdvd60 : ∀ (x : ℤ) (p q : Fin 6), ang p = 2 * x → ang q = (n : ℤ) - 2 * x → (n : ℤ) ∣ 60 * x := by
      intro x p q hp hq
      have h1 := hpair30 p q
      rw [hdiv q p, ← Complex.exp_nat_mul] at h1
      have h1' : cexp (I * (((30 * ((ang p - ang q : ℤ) : ℝ) * Real.pi / (n : ℝ)) : ℝ) : ℂ)) = 1 := by
        convert h1 using 2; push_cast; ring
      obtain ⟨k, hk⟩ := (cexp_I_mul_eq_one_iff _).mp h1'
      have hm : 30 * ((ang p - ang q : ℤ) : ℝ) = 2 * (n : ℝ) * (k : ℝ) := by
        have h2 := congrArg (· * (n : ℝ)) hk
        field_simp [hnR] at h2
        linarith
      have hZ : 30 * (ang p - ang q) = 2 * (n : ℤ) * k := by exact_mod_cast hm
      rw [hp, hq] at hZ
      exact ⟨k + 15, by linarith⟩
    exact ⟨hdvd60 a 0 1 rfl rfl, hdvd60 b 2 3 rfl rfl, hdvd60 c 4 5 rfl rfl⟩

end A338123CJ


namespace A338123Geom

open OMA.S_oeis_a338123

/-! ### Part 2A: Basic trigonometry, cross product, and 3-fold rotational symmetry -/

lemma cross_unitVector (α β : ℝ) :
    cross (unitVector α) (unitVector β) = Real.sin (β - α) := by
  simp only [cross, unitVector, Real.sin_sub]
  ring

lemma cross_self (u : Point) : cross u u = 0 := by
  simp [cross]; ring

lemma cross_antisymm (u v : Point) : cross u v = -cross v u := by
  simp [cross]; ring

lemma cross_add_left (u v w : Point) : cross (u + v) w = cross u w + cross v w := by
  simp [cross]; ring

lemma cross_sub_left (u v w : Point) : cross (u - v) w = cross u w - cross v w := by
  simp [cross]; ring

lemma cross_smul_left (c : ℝ) (u v : Point) : cross (c • u) v = c * cross u v := by
  simp [cross]; ring

lemma cross_smul_right (c : ℝ) (u v : Point) : cross u (c • v) = c * cross u v := by
  simp [cross]; ring

lemma unitVector_sq_sum (θ : ℝ) : (unitVector θ).1 ^ 2 + (unitVector θ).2 ^ 2 = 1 := by
  simp [unitVector, Real.cos_sq_add_sin_sq]

lemma unitVector_ne_zero (θ : ℝ) : unitVector θ ≠ (0 : Point) := by
  intro h
  have h1 := unitVector_sq_sum θ
  rw [h] at h1
  norm_num at h1

lemma unitVector_eq_iff (α β : ℝ) :
    unitVector α = unitVector β ↔ ∃ k : ℤ, β = α + 2 * Real.pi * k := by
  constructor
  · intro h
    have hcos : Real.cos α = Real.cos β := congrArg Prod.fst h
    have hsin : Real.sin α = Real.sin β := congrArg Prod.snd h
    have hcs : Real.cos (β - α) = 1 := by
      rw [Real.cos_sub, ← hcos, ← hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    have hsn : Real.sin (β - α) = 0 := by
      rw [Real.sin_sub, ← hcos, ← hsin]; ring
    have hcexp : Complex.exp (((β - α : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcs, hsn]; simp
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hcexp
    have hEqC : (((β - α : ℝ) : ℂ)) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hk]; push_cast; ring
    have hEqR : β - α = (k : ℝ) * (2 * Real.pi) := Complex.ofReal_injective hEqC
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    apply Prod.ext
    · simp only [unitVector]
      rw [show α + 2 * Real.pi * (k : ℝ) = α + (k : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi]
    · simp only [unitVector]
      rw [show α + 2 * Real.pi * (k : ℝ) = α + (k : ℝ) * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi]

lemma smul_unitVector_eq_iff {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (α β : ℝ) :
    t • unitVector α = s • unitVector β ↔ t = s ∧ unitVector α = unitVector β := by
  constructor
  · intro h
    have h1 : (t * (unitVector α).1) ^ 2 + (t * (unitVector α).2) ^ 2 =
        (s * (unitVector β).1) ^ 2 + (s * (unitVector β).2) ^ 2 := by
      have hf := congrArg Prod.fst h
      have hs' := congrArg Prod.snd h
      dsimp at hf hs'
      rw [hf, hs']
    have hsq : t ^ 2 = s ^ 2 := by
      have hu := unitVector_sq_sum α
      have hv := unitVector_sq_sum β
      nlinarith
    have hts : t = s := by nlinarith
    subst hts
    refine ⟨rfl, ?_⟩
    apply Prod.ext
    · have hf := congrArg Prod.fst h; dsimp at hf; exact mul_left_cancel₀ ht.ne' hf
    · have hs' := congrArg Prod.snd h; dsimp at hs'; exact mul_left_cancel₀ ht.ne' hs'
  · rintro ⟨rfl, hu⟩; rw [hu]

lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]
  ring

lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]

lemma cos_five_pi_div_six : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
  rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]

lemma sin_five_pi_div_six : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
  rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]

lemma cos_seven_pi_div_six : Real.cos (7 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
  rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_six]

lemma sin_seven_pi_div_six : Real.sin (7 * Real.pi / 6) = -1 / 2 := by
  rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_six]
  ring

lemma startPoint_zero : startPoint 0 = (1, 0) := by
  simp [startPoint, unitVector]

lemma startPoint_one : startPoint 1 = (-1 / 2, Real.sqrt 3 / 2) := by
  simp only [startPoint, unitVector, Fin.val_one, Nat.cast_one, mul_one,
    cos_two_pi_div_three, sin_two_pi_div_three]

lemma startPoint_two : startPoint 2 = (-1 / 2, -(Real.sqrt 3 / 2)) := by
  simp only [startPoint, unitVector]
  have h1 : 2 * Real.pi * ((2 : Fin 3).val : ℝ) / 3 = 4 * Real.pi / 3 := by norm_num; ring
  rw [h1, cos_four_pi_div_three, sin_four_pi_div_three]

lemma startPoint_injective : Function.Injective startPoint := by
  intro i j h
  have hsq : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  fin_cases i <;> fin_cases j
  · rfl
  · change startPoint 0 = startPoint 1 at h; rw [startPoint_zero, startPoint_one] at h; have := congrArg Prod.fst h; norm_num at this
  · change startPoint 0 = startPoint 2 at h; rw [startPoint_zero, startPoint_two] at h; have := congrArg Prod.fst h; norm_num at this
  · change startPoint 1 = startPoint 0 at h; rw [startPoint_one, startPoint_zero] at h; have := congrArg Prod.fst h; norm_num at this
  · rfl
  · change startPoint 1 = startPoint 2 at h; rw [startPoint_one, startPoint_two] at h; have := congrArg Prod.snd h; linarith
  · change startPoint 2 = startPoint 0 at h; rw [startPoint_two, startPoint_zero] at h; have := congrArg Prod.fst h; norm_num at this
  · change startPoint 2 = startPoint 1 at h; rw [startPoint_two, startPoint_one] at h; have := congrArg Prod.snd h; linarith
  · rfl

lemma startPoint_one_sub_zero :
    startPoint 1 - startPoint 0 = Real.sqrt 3 • unitVector (5 * Real.pi / 6) := by
  rw [startPoint_one, startPoint_zero]
  apply Prod.ext
  · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, unitVector, cos_five_pi_div_six]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, unitVector, sin_five_pi_div_six]
    ring

lemma startPoint_two_sub_zero :
    startPoint 2 - startPoint 0 = Real.sqrt 3 • unitVector (7 * Real.pi / 6) := by
  rw [startPoint_two, startPoint_zero]
  apply Prod.ext
  · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, unitVector, cos_seven_pi_div_six]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, unitVector, sin_seven_pi_div_six]
    ring

/-- Counterclockwise rotation by `2π / 3`. -/
noncomputable def rot (p : Point) : Point :=
  (-p.1 / 2 - (Real.sqrt 3 / 2) * p.2, (Real.sqrt 3 / 2) * p.1 - p.2 / 2)

lemma rot_add (u v : Point) : rot (u + v) = rot u + rot v := by
  apply Prod.ext <;> simp [rot] <;> ring

lemma rot_sub (u v : Point) : rot (u - v) = rot u - rot v := by
  apply Prod.ext <;> simp [rot] <;> ring

lemma rot_smul (c : ℝ) (u : Point) : rot (c • u) = c • rot u := by
  apply Prod.ext <;> simp [rot] <;> ring

lemma rot_cube (p : Point) : rot (rot (rot p)) = p := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3c : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, h3]
  apply Prod.ext <;> simp only [rot] <;> (ring_nf; rw [h3c, h3]; ring)

lemma rot_injective : Function.Injective rot := by
  intro p q h
  have := congrArg (fun x => rot (rot x)) h
  simpa [rot_cube] using this

lemma cross_rot (u v : Point) : cross (rot u) (rot v) = cross u v := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [cross, rot]; ring_nf; rw [h3]; ring

lemma rot_unitVector (θ : ℝ) : rot (unitVector θ) = unitVector (θ + 2 * Real.pi / 3) := by
  apply Prod.ext
  · simp only [rot, unitVector, Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three]; ring
  · simp only [rot, unitVector, Real.sin_add, cos_two_pi_div_three, sin_two_pi_div_three]; ring

lemma rot_startPoint (i : Fin 3) : rot (startPoint i) = startPoint (i + 1) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i
  · change rot (startPoint 0) = startPoint 1; rw [startPoint_zero, startPoint_one]; apply Prod.ext <;> simp [rot]
  · change rot (startPoint 1) = startPoint 2; rw [startPoint_one, startPoint_two]
    apply Prod.ext
    · simp only [rot]; ring_nf; rw [h3]; ring
    · simp only [rot]; ring
  · change rot (startPoint 2) = startPoint 0; rw [startPoint_two, startPoint_zero]
    apply Prod.ext
    · simp only [rot]; ring_nf; rw [h3]; ring
    · simp only [rot]; ring

def rotRay {n : ℕ} (r : Ray n) : Ray n := (r.1 + 1, r.2)

lemma rot_direction (n : ℕ) (r : Ray n) : rot (direction n r) = direction n (rotRay r) := by
  rw [direction, rot_unitVector, direction, rotRay]
  rcases r with ⟨i, j⟩
  fin_cases i
  · congr 1; simp; ring
  · congr 1; simp; ring
  · rw [unitVector_eq_iff]
    refine ⟨-1, ?_⟩
    simp; ring

lemma rot_rayPoint (n : ℕ) (r : Ray n) (t : ℝ) :
    rot (rayPoint n r t) = rayPoint n (rotRay r) t := by
  simp only [rayPoint, rot_add, rot_smul, rot_startPoint, rot_direction, rotRay]

lemma determinant_rot (n : ℕ) (r s : Ray n) :
    determinant n (rotRay r) (rotRay s) = determinant n r s := by
  simp only [determinant, ← rot_direction, cross_rot]

lemma crossingParameter_rot (n : ℕ) (r s : Ray n) :
    crossingParameter n (rotRay r) (rotRay s) = crossingParameter n r s := by
  rw [crossingParameter, determinant_rot]
  have h1 : startPoint (rotRay s).1 - startPoint (rotRay r).1 = rot (startPoint s.1 - startPoint r.1) := by
    rw [rot_sub, rot_startPoint, rot_startPoint]; rfl
  rw [h1, ← rot_direction, cross_rot]; rfl

lemma onStoppedRay_rot (n : ℕ) (r : Ray n) (t : ℝ) :
    onStoppedRay n (rotRay r) t ↔ onStoppedRay n r t := by
  simp only [onStoppedRay]
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun i u hi hu1 hu2 heq => ?_⟩
    have hrot := congrArg rot heq
    rw [rot_rayPoint, rot_startPoint] at hrot
    exact h (i + 1) u (by intro h1; exact hi (add_right_cancel h1)) hu1 hu2 hrot
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun i u hi hu1 hu2 heq => ?_⟩
    have hrot := congrArg (fun x => rot (rot x)) heq
    have hrc : rot (rot (rot (rayPoint n r u))) = rayPoint n r u := rot_cube _
    rw [← rot_rayPoint] at hrot
    rw [hrc] at hrot
    have hsp : rot (rot (startPoint i)) = startPoint (i + 2) := by
      rw [rot_startPoint, rot_startPoint, add_assoc]; rfl
    rw [hsp] at hrot
    have hne : i + 2 ≠ r.1 := by
      intro h1; apply hi; rw [rotRay]; dsimp; rw [← h1, add_assoc]; fin_cases i <;> decide
    exact h (i + 2) u hne hu1 hu2 hrot

lemma isCrossing_rot (n : ℕ) (r s : Ray n) :
    isCrossing n (rotRay r) (rotRay s) ↔ isCrossing n r s := by
  simp only [isCrossing, determinant_rot, crossingParameter_rot, onStoppedRay_rot]

lemma escapes_rot (n : ℕ) (r : Ray n) : escapes n (rotRay r) ↔ escapes n r := by
  simp only [escapes]
  constructor
  · intro h i t hi ht heq
    have hrot := congrArg rot heq
    rw [rot_rayPoint, rot_startPoint] at hrot
    exact h (i + 1) t (by intro h1; exact hi (add_right_cancel h1)) ht hrot
  · intro h i t hi ht heq
    have hrot := congrArg (fun x => rot (rot x)) heq
    rw [← rot_rayPoint, rot_cube] at hrot
    have hsp : rot (rot (startPoint i)) = startPoint (i + 2) := by
      rw [rot_startPoint, rot_startPoint, add_assoc]; rfl
    rw [hsp] at hrot
    have hne : i + 2 ≠ r.1 := by
      intro h1; apply hi; rw [rotRay]; dsimp; rw [← h1, add_assoc]; fin_cases i <;> decide
    exact h (i + 2) t hne ht hrot

/-! ### Part 2B: Stopping condition and `boundaryVertices` count (H3) -/

lemma rayPoint_zero_eq_startPoint {n : ℕ} (hn : 0 < n) (j : Fin n) {t : ℝ} (ht : 0 < t) :
    (rayPoint n (0, j) t = startPoint 1 ↔ 12 * j.val = 5 * n ∧ t = Real.sqrt 3) ∧
    (rayPoint n (0, j) t = startPoint 2 ↔ 12 * j.val = 7 * n ∧ t = Real.sqrt 3) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hdir : direction n (0, j) = unitVector (2 * Real.pi * (j.val : ℝ) / (n : ℝ)) := by
    simp only [direction, Fin.val_zero, Nat.cast_zero, zero_div, zero_add]; congr 1; ring
  have hsub : ∀ i : Fin 3, rayPoint n (0, j) t = startPoint i ↔
      t • unitVector (2 * Real.pi * (j.val : ℝ) / (n : ℝ)) = startPoint i - startPoint 0 := by
    intro i; simp only [rayPoint, hdir]; constructor <;> intro h
    · rw [← h]; simp
    · rw [h]; simp
  constructor
  · rw [hsub 1, startPoint_one_sub_zero, smul_unitVector_eq_iff ht hsq3, unitVector_eq_iff]
    constructor
    · rintro ⟨rfl, k, hk⟩
      have hmul : 5 * (n : ℝ) = 12 * (j.val : ℝ) + 12 * (n : ℝ) * (k : ℝ) := by
        have h1 := congrArg (· * (12 * (n : ℝ))) hk
        field_simp [hnR] at h1
        linarith
      have hZ : (5 * n : ℤ) = 12 * (j.val : ℤ) + 12 * (n : ℤ) * k := by exact_mod_cast hmul
      have hjlt : j.val < n := j.isLt
      have hk0 : k = 0 := by nlinarith
      subst hk0
      exact ⟨by omega, rfl⟩
    · rintro ⟨hj, rfl⟩
      refine ⟨rfl, 0, ?_⟩
      have hjR : 12 * (j.val : ℝ) = 5 * (n : ℝ) := by exact_mod_cast hj
      simp only [Int.cast_zero, mul_zero, add_zero]
      field_simp [hnR]; linarith
  · rw [hsub 2, startPoint_two_sub_zero, smul_unitVector_eq_iff ht hsq3, unitVector_eq_iff]
    constructor
    · rintro ⟨rfl, k, hk⟩
      have hmul : 7 * (n : ℝ) = 12 * (j.val : ℝ) + 12 * (n : ℝ) * (k : ℝ) := by
        have h1 := congrArg (· * (12 * (n : ℝ))) hk
        field_simp [hnR] at h1
        linarith
      have hZ : (7 * n : ℤ) = 12 * (j.val : ℤ) + 12 * (n : ℤ) * k := by exact_mod_cast hmul
      have hjlt : j.val < n := j.isLt
      have hk0 : k = 0 := by nlinarith
      subst hk0
      exact ⟨by omega, rfl⟩
    · rintro ⟨hj, rfl⟩
      refine ⟨rfl, 0, ?_⟩
      have hjR : 12 * (j.val : ℝ) = 7 * (n : ℝ) := by exact_mod_cast hj
      simp only [Int.cast_zero, mul_zero, add_zero]
      field_simp [hnR]; linarith

lemma rayPoint_eq_startPoint_iff {n : ℕ} (hn : 0 < n) (r : Ray n) (i : Fin 3) {t : ℝ} (ht : 0 < t)
    (hi : i ≠ r.1) :
    rayPoint n r t = startPoint i ↔
      ((i = r.1 + 1 ∧ 12 * r.2.val = 5 * n) ∨ (i = r.1 + 2 ∧ 12 * r.2.val = 7 * n)) ∧
      t = Real.sqrt 3 := by
  rcases r with ⟨a, j⟩
  have hcase0 : ∀ (k : Fin 3), k ≠ 0 →
      (rayPoint n (0, j) t = startPoint k ↔
        ((k = 1 ∧ 12 * j.val = 5 * n) ∨ (k = 2 ∧ 12 * j.val = 7 * n)) ∧ t = Real.sqrt 3) := by
    intro k hk
    fin_cases k
    · exact absurd rfl hk
    · simp [(rayPoint_zero_eq_startPoint hn j ht).1]
    · simp [(rayPoint_zero_eq_startPoint hn j ht).2]
  fin_cases a
  · exact hcase0 i hi
  · have hrot : rayPoint n (1, j) t = startPoint i ↔ rayPoint n (0, j) t = startPoint (i + 2) := by
      constructor
      · intro h; have := congrArg (fun x => rot (rot x)) h
        have h1 : rot (rot (rayPoint n (1, j) t)) = rayPoint n (0, j) t := by
          rw [rot_rayPoint, rot_rayPoint]; rfl
        have h2 : rot (rot (startPoint i)) = startPoint (i + 2) := by
          rw [rot_startPoint, rot_startPoint, add_assoc]; rfl
        rw [h1, h2] at this; exact this
      · intro h; have := congrArg rot h
        rw [rot_rayPoint, rot_startPoint] at this
        simpa [rotRay, add_assoc] using this
    change rayPoint n (1, j) t = startPoint i ↔
      ((i = 1 + 1 ∧ 12 * j.val = 5 * n) ∨ (i = 1 + 2 ∧ 12 * j.val = 7 * n)) ∧ t = Real.sqrt 3
    rw [hrot, hcase0 (i + 2) (by intro h; apply hi; dsimp only; fin_cases i <;> simp_all)]
    fin_cases i <;> simp_all
  · have hrot : rayPoint n (2, j) t = startPoint i ↔ rayPoint n (0, j) t = startPoint (i + 1) := by
      constructor
      · intro h; have := congrArg rot h
        rw [rot_rayPoint, rot_startPoint] at this; exact this
      · intro h; have := congrArg (fun x => rot (rot x)) h
        have h1 : rot (rot (rayPoint n (0, j) t)) = rayPoint n (2, j) t := by
          rw [rot_rayPoint, rot_rayPoint]; rfl
        have h2 : rot (rot (startPoint (i + 1))) = startPoint i := by
          rw [rot_startPoint, rot_startPoint]; fin_cases i <;> rfl
        rw [h1, h2] at this; exact this
    change rayPoint n (2, j) t = startPoint i ↔
      ((i = 2 + 1 ∧ 12 * j.val = 5 * n) ∨ (i = 2 + 2 ∧ 12 * j.val = 7 * n)) ∧ t = Real.sqrt 3
    rw [hrot, hcase0 (i + 1) (by intro h; apply hi; dsimp only; fin_cases i <;> simp_all)]
    fin_cases i <;> simp_all

lemma escapes_iff {n : ℕ} (hn : 0 < n) (r : Ray n) :
    escapes n r ↔ 12 * r.2.val ≠ 5 * n ∧ 12 * r.2.val ≠ 7 * n := by
  rcases r with ⟨a, j⟩
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have ha1 : a + 1 ≠ a := by fin_cases a <;> decide
  have ha2 : a + 2 ≠ a := by fin_cases a <;> decide
  constructor
  · intro hesc
    constructor
    · intro h5
      exact hesc (a + 1) (Real.sqrt 3) ha1 hsq3
        ((rayPoint_eq_startPoint_iff hn (a, j) (a + 1) hsq3 ha1).mpr
          ⟨Or.inl ⟨rfl, h5⟩, rfl⟩)
    · intro h7
      exact hesc (a + 2) (Real.sqrt 3) ha2 hsq3
        ((rayPoint_eq_startPoint_iff hn (a, j) (a + 2) hsq3 ha2).mpr
          ⟨Or.inr ⟨rfl, h7⟩, rfl⟩)
  · rintro ⟨h5, h7⟩ i t hi ht heq
    have h := (rayPoint_eq_startPoint_iff hn (a, j) i ht hi).mp heq
    rcases h.1 with ⟨_, h5'⟩ | ⟨_, h7'⟩
    · exact h5 h5'
    · exact h7 h7'

lemma onStoppedRay_iff {n : ℕ} (hn : 0 < n) (r : Ray n) (t : ℝ) :
    onStoppedRay n r t ↔ 0 ≤ t ∧ ((12 * r.2.val = 5 * n ∨ 12 * r.2.val = 7 * n) → t ≤ Real.sqrt 3) := by
  rcases r with ⟨a, j⟩
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun h57 => ?_⟩
    by_contra hgt
    push Not at hgt
    rcases h57 with h5 | h7
    · exact h (a + 1) (Real.sqrt 3) (by dsimp; fin_cases a <;> decide) hsq3 hgt
        ((rayPoint_eq_startPoint_iff hn (a, j) (a + 1) hsq3 (by dsimp; fin_cases a <;> decide)).mpr
          ⟨Or.inl ⟨rfl, h5⟩, rfl⟩)
    · exact h (a + 2) (Real.sqrt 3) (by dsimp; fin_cases a <;> decide) hsq3 hgt
        ((rayPoint_eq_startPoint_iff hn (a, j) (a + 2) hsq3 (by dsimp; fin_cases a <;> decide)).mpr
          ⟨Or.inr ⟨rfl, h7⟩, rfl⟩)
  · rintro ⟨ht, hle⟩
    refine ⟨ht, fun i u hi hu1 hu2 heq => ?_⟩
    have h := (rayPoint_eq_startPoint_iff hn (a, j) i hu1 hi).mp heq
    have : t ≤ Real.sqrt 3 := hle (by rcases h.1 with ⟨_, h5⟩ | ⟨_, h7⟩; exact Or.inl h5; exact Or.inr h7)
    linarith [h.2]

theorem boundaryVertices_card {n : ℕ} (hn : 3 ≤ n) :
    (boundaryVertices n).card = if 12 ∣ n then 3 * n - 6 else 3 * n := by
  classical
  have hn0 : 0 < n := by omega
  have hfilt : boundaryVertices n =
      (Finset.univ : Finset (Ray n)).filter (fun r => 12 * r.2.val ≠ 5 * n ∧ 12 * r.2.val ≠ 7 * n) := by
    ext r; simp only [boundaryVertices, Finset.mem_filter, Finset.mem_univ, true_and, escapes_iff hn0]
  rw [hfilt]
  set bad : Finset (Ray n) := (Finset.univ : Finset (Ray n)).filter
    (fun r => 12 * r.2.val = 5 * n ∨ 12 * r.2.val = 7 * n)
  have hcomp : ((Finset.univ : Finset (Ray n)).filter
      (fun r => 12 * r.2.val ≠ 5 * n ∧ 12 * r.2.val ≠ 7 * n)).card + bad.card = 3 * n := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Ray n)))
      (p := fun r => 12 * r.2.val = 5 * n ∨ 12 * r.2.val = 7 * n)
    have h2 : (Finset.univ : Finset (Ray n)).card = 3 * n := by simp
    rw [h2] at h1
    have h3 : (Finset.univ : Finset (Ray n)).filter (fun r => ¬ (12 * r.2.val = 5 * n ∨ 12 * r.2.val = 7 * n)) =
        (Finset.univ : Finset (Ray n)).filter (fun r => 12 * r.2.val ≠ 5 * n ∧ 12 * r.2.val ≠ 7 * n) := by
      ext r; simp [not_or]
    rw [h3] at h1
    change bad.card + _ = _ at h1
    omega
  split_ifs with h12
  · rcases h12 with ⟨k, rfl⟩
    have hbad : bad = (Finset.univ : Finset (Fin 3)) ×ˢ
        ({⟨5 * k, by omega⟩, ⟨7 * k, by omega⟩} : Finset (Fin (12 * k))) := by
      ext ⟨i, j⟩
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    have hne : (⟨5 * k, by omega⟩ : Fin (12 * k)) ≠ ⟨7 * k, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hbc : bad.card = 6 := by
      rw [hbad, Finset.card_product, Finset.card_fin, Finset.card_pair hne]
    omega
  · have hbad : bad = ∅ := by
      ext ⟨i, j⟩
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro (h5 | h7) <;> apply h12
      · exact ⟨(j.val : ℕ) / 5 + 0, by omega⟩
      · exact ⟨(j.val : ℕ) / 7 + 0, by omega⟩
    rw [hbad, Finset.card_empty] at hcomp
    omega

/-! ### Part 2C: Sign of `sin(2π k / (12 n))` and pairwise crossing arithmetic (H4) -/

lemma sin_two_pi_div_sign {m : ℕ} (hm : 0 < m) (k : ℤ) :
    (0 < Real.sin (2 * Real.pi * (k : ℝ) / (2 * (m : ℝ))) ↔ 0 < k % (2 * (m : ℤ)) ∧ k % (2 * (m : ℤ)) < m) ∧
    (Real.sin (2 * Real.pi * (k : ℝ) / (2 * (m : ℝ))) < 0 ↔ (m : ℤ) < k % (2 * (m : ℤ)) ∧ k % (2 * (m : ℤ)) < 2 * m) ∧
    (Real.sin (2 * Real.pi * (k : ℝ) / (2 * (m : ℝ))) = 0 ↔ k % (2 * (m : ℤ)) = 0 ∨ k % (2 * (m : ℤ)) = m) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpi : 0 < Real.pi := Real.pi_pos
  set r : ℤ := k % (2 * (m : ℤ))
  set q : ℤ := k / (2 * (m : ℤ))
  have hkr : k = 2 * (m : ℤ) * q + r := by
    have := Int.emod_add_mul_ediv k (2 * (m : ℤ))
    linarith
  have hr0 : 0 ≤ r := Int.emod_nonneg k (by omega)
  have hrm : r < 2 * (m : ℤ) := Int.emod_lt_of_pos k (by omega)
  have hsin_eq : Real.sin (2 * Real.pi * (k : ℝ) / (2 * (m : ℝ))) =
      Real.sin (Real.pi * (r : ℝ) / (m : ℝ)) := by
    have h1 : 2 * Real.pi * (k : ℝ) / (2 * (m : ℝ)) =
        Real.pi * (r : ℝ) / (m : ℝ) + (q : ℝ) * (2 * Real.pi) := by
      have hkrR : (k : ℝ) = 2 * (m : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hkr
      rw [hkrR]; field_simp [hmR.ne']; ring
    rw [h1, Real.sin_add_int_mul_two_pi]
  rw [hsin_eq]
  have hpos : 0 < r → r < m → 0 < Real.sin (Real.pi * (r : ℝ) / (m : ℝ)) := by
    intro h1 h2
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast h1
      positivity
    · have : (r : ℝ) < (m : ℝ) := by exact_mod_cast h2
      rw [div_lt_iff₀ hmR]; nlinarith
  have hneg : (m : ℤ) < r → r < 2 * m → Real.sin (Real.pi * (r : ℝ) / (m : ℝ)) < 0 := by
    intro h1 h2
    have hrew : Real.pi * (r : ℝ) / (m : ℝ) = Real.pi * ((r - m : ℤ) : ℝ) / (m : ℝ) + Real.pi := by
      push_cast; field_simp [hmR.ne']; ring
    rw [hrew, Real.sin_add_pi]
    have h3 : 0 < Real.sin (Real.pi * ((r - m : ℤ) : ℝ) / (m : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · have : (0 : ℝ) < ((r - m : ℤ) : ℝ) := by exact_mod_cast (show 0 < r - m by omega)
        positivity
      · have : ((r - m : ℤ) : ℝ) < (m : ℝ) := by exact_mod_cast (show r - m < m by omega)
        rw [div_lt_iff₀ hmR]; nlinarith
    linarith
  have hzero0 : r = 0 → Real.sin (Real.pi * (r : ℝ) / (m : ℝ)) = 0 := by
    intro h; simp [h]
  have hzerom : r = m → Real.sin (Real.pi * (r : ℝ) / (m : ℝ)) = 0 := by
    intro h; rw [h]; simp [mul_div_cancel_right₀ _ hmR.ne']
  refine ⟨⟨?_, fun ⟨h1, h2⟩ => hpos h1 h2⟩, ⟨?_, fun ⟨h1, h2⟩ => hneg h1 h2⟩, ⟨?_, ?_⟩⟩
  · intro hp
    by_contra h
    have : r = 0 ∨ r = m ∨ (m : ℤ) < r := by omega
    rcases this with h0 | h1 | h2
    · linarith [hzero0 h0]
    · linarith [hzerom h1]
    · linarith [hneg h2 hrm]
  · intro hn'
    by_contra h
    have : r = 0 ∨ (0 < r ∧ r < m) ∨ r = m := by omega
    rcases this with h0 | ⟨h1, h2⟩ | h3
    · linarith [hzero0 h0]
    · linarith [hpos h1 h2]
    · linarith [hzerom h3]
  · intro hz
    by_contra h
    have : (0 < r ∧ r < m) ∨ ((m : ℤ) < r ∧ r < 2 * m) := by omega
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith [hpos h1 h2]
    · linarith [hneg h1 h2]
  · rintro (h0 | hm')
    · exact hzero0 h0
    · exact hzerom hm'

/-- Pure integer crossing predicate for off-side rays `(0, j0)` and `(1, j1)`. -/
def offsideCross (n j0 j1 : ℕ) : Prop :=
  12 * j0 ≠ 5 * n ∧ 12 * j0 ≠ 7 * n ∧ 12 * j1 ≠ 5 * n ∧ 12 * j1 ≠ 7 * n ∧
  let M : ℤ := 12 * (n : ℤ)
  let A : ℤ := (12 * (j0 : ℤ) - 5 * (n : ℤ)) % M
  let B : ℤ := (12 * (j1 : ℤ) - (n : ℤ)) % M
  let D : ℤ := (4 * (n : ℤ) + 12 * ((j1 : ℤ) - (j0 : ℤ))) % M
  (0 < A ∧ A < 6 * (n : ℤ) ∧ 0 < B ∧ B < 6 * (n : ℤ) ∧ 0 < D ∧ D < 6 * (n : ℤ)) ∨
  (6 * (n : ℤ) < A ∧ A < M ∧ 6 * (n : ℤ) < B ∧ B < M ∧ 6 * (n : ℤ) < D ∧ D < M)

instance (n j0 j1 : ℕ) : Decidable (offsideCross n j0 j1) := by
  unfold offsideCross; infer_instance

lemma det_01 (n : ℕ) (j0 j1 : Fin n) :
    determinant n (0, j0) (1, j1) =
      Real.sin (2 * Real.pi * ((4 * (n : ℤ) + 12 * ((j1.val : ℤ) - (j0.val : ℤ)) : ℤ) : ℝ) / (2 * ((6 * n : ℕ) : ℝ))) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (Fin.pos j0).ne').ne'
  simp only [determinant, direction, cross_unitVector, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  congr 1; push_cast; field_simp [hnR]; ring

lemma num0_01 (n : ℕ) (j1 : Fin n) :
    cross (startPoint 1 - startPoint 0) (direction n (1, j1)) =
      Real.sqrt 3 * Real.sin (2 * Real.pi * ((12 * (j1.val : ℤ) - (n : ℤ) : ℤ) : ℝ) / (2 * ((6 * n : ℕ) : ℝ))) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (Fin.pos j1).ne').ne'
  rw [startPoint_one_sub_zero, cross_smul_left, direction, cross_unitVector]
  congr 2; simp only [Fin.val_one, Nat.cast_one]; push_cast; field_simp [hnR]; ring

lemma num1_01 (n : ℕ) (j0 : Fin n) :
    cross (startPoint 0 - startPoint 1) (direction n (0, j0)) =
      -(Real.sqrt 3 * Real.sin (2 * Real.pi * ((12 * (j0.val : ℤ) - 5 * (n : ℤ) : ℤ) : ℝ) / (2 * ((6 * n : ℕ) : ℝ)))) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (Fin.pos j0).ne').ne'
  have h1 : startPoint 0 - startPoint 1 = -(startPoint 1 - startPoint 0) := by simp
  rw [h1, startPoint_one_sub_zero, show -(Real.sqrt 3 • unitVector (5 * Real.pi / 6)) =
    (-Real.sqrt 3) • unitVector (5 * Real.pi / 6) by simp,
    cross_smul_left, direction, cross_unitVector]
  have hang : 2 * Real.pi * (((0 : Fin 3).val : ℝ) / 3 + (j0.val : ℝ) / (n : ℝ)) - 5 * Real.pi / 6 =
      2 * Real.pi * ((12 * (j0.val : ℤ) - 5 * (n : ℤ) : ℤ) : ℝ) / (2 * ((6 * n : ℕ) : ℝ)) := by
    simp only [Fin.val_zero, Nat.cast_zero]; push_cast; field_simp [hnR]; ring
  rw [hang]; ring

lemma rayPoint_crossing_eq {n : ℕ} {r s : Ray n} (hdet : determinant n r s ≠ 0) :
    rayPoint n r (crossingParameter n r s) = rayPoint n s (crossingParameter n s r) := by
  have hdet' : (direction n r).1 * (direction n s).2 - (direction n r).2 * (direction n s).1 ≠ 0 := hdet
  have hsr : (direction n s).1 * (direction n r).2 - (direction n s).2 * (direction n r).1 =
      -((direction n r).1 * (direction n s).2 - (direction n r).2 * (direction n s).1) := by ring
  have hcancel : ∀ x y : ℝ, x / ((direction n r).1 * (direction n s).2 - (direction n r).2 * (direction n s).1) * y *
      ((direction n r).1 * (direction n s).2 - (direction n r).2 * (direction n s).1) = x * y := by
    intro x y; rw [mul_right_comm, div_mul_cancel₀ _ hdet']
  apply Prod.ext
  · simp only [rayPoint, crossingParameter, determinant, cross, Prod.fst_add, Prod.smul_fst,
      smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
    rw [hsr, div_neg]
    apply mul_right_cancel₀ hdet'
    simp only [add_mul, neg_mul, hcancel]
    ring
  · simp only [rayPoint, crossingParameter, determinant, cross, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
    rw [hsr, div_neg]
    apply mul_right_cancel₀ hdet'
    simp only [add_mul, neg_mul, hcancel]
    ring

lemma rayPoint_eq_iff_unique {n : ℕ} {r s : Ray n} (hdet : determinant n r s ≠ 0)
    (t u : ℝ) :
    rayPoint n r t = rayPoint n s u ↔
      t = crossingParameter n r s ∧ u = crossingParameter n s r := by
  constructor
  · intro heq
    have h1 : t • direction n r - u • direction n s = startPoint s.1 - startPoint r.1 := by
      simp only [rayPoint] at heq
      apply Prod.ext
      · have := congrArg Prod.fst heq; dsimp at this ⊢; linarith
      · have := congrArg Prod.snd heq; dsimp at this ⊢; linarith
    have hc1 := congrArg (fun p => cross p (direction n s)) h1
    rw [cross_sub_left, cross_smul_left, cross_smul_left, cross_self, mul_zero, sub_zero] at hc1
    have ht : t = crossingParameter n r s := by
      rw [crossingParameter, ← hc1]
      exact (mul_div_cancel_right₀ t hdet).symm
    have hc2 := congrArg (fun p => cross p (direction n r)) h1
    rw [cross_sub_left, cross_smul_left, cross_smul_left, cross_self, mul_zero, zero_sub] at hc2
    have hdet_sr : determinant n s r ≠ 0 := by rw [determinant, cross_antisymm]; exact neg_ne_zero.mpr hdet
    have hu : u = crossingParameter n s r := by
      rw [crossingParameter]
      have hsub : startPoint r.1 - startPoint s.1 = -(startPoint s.1 - startPoint r.1) := by simp
      rw [hsub, show -(startPoint s.1 - startPoint r.1) = (-1 : ℝ) • (startPoint s.1 - startPoint r.1) by simp,
        cross_smul_left, ← hc2]
      have : -1 * -(u * cross (direction n s) (direction n r)) = u * determinant n s r := by
        rw [determinant]; ring
      rw [this]
      exact (mul_div_cancel_right₀ u hdet_sr).symm
    exact ⟨ht, hu⟩
  · rintro ⟨rfl, rfl⟩
    exact rayPoint_crossing_eq hdet

lemma offsideCross_iff_crossing {n : ℕ} (hn : 0 < n) (j0 j1 : Fin n)
    (h0_5 : 12 * j0.val ≠ 5 * n) (h0_7 : 12 * j0.val ≠ 7 * n)
    (h1_5 : 12 * j1.val ≠ 5 * n) (h1_7 : 12 * j1.val ≠ 7 * n) :
    offsideCross n j0.val j1.val ↔
      determinant n (0, j0) (1, j1) ≠ 0 ∧
      0 < crossingParameter n (0, j0) (1, j1) ∧
      0 < crossingParameter n (1, j1) (0, j0) := by
  have hm : 0 < 6 * n := by omega
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h2m : (2 * ((6 * n : ℕ) : ℤ)) = 12 * (n : ℤ) := by push_cast; ring
  have hA := sin_two_pi_div_sign hm (12 * (j0.val : ℤ) - 5 * (n : ℤ))
  have hB := sin_two_pi_div_sign hm (12 * (j1.val : ℤ) - (n : ℤ))
  have hD := sin_two_pi_div_sign hm (4 * (n : ℤ) + 12 * ((j1.val : ℤ) - (j0.val : ℤ)))
  rw [h2m] at hA hB hD
  have hdet_eq := det_01 n j0 j1
  have hnum0_eq := num0_01 n j1
  have hnum1_eq := num1_01 n j0
  have hdet_sr : determinant n (1, j1) (0, j0) = -determinant n (0, j0) (1, j1) := cross_antisymm _ _
  have hcp0 : crossingParameter n (0, j0) (1, j1) =
      Real.sqrt 3 * Real.sin (2 * Real.pi * ((12 * (j1.val : ℤ) - (n : ℤ) : ℤ) : ℝ) / (2 * ((6 * n : ℕ) : ℝ))) /
      Real.sin (2 * Real.pi * ((4 * (n : ℤ) + 12 * ((j1.val : ℤ) - (j0.val : ℤ)) : ℤ) : ℝ) / (2 * ((6 * n : ℕ) : ℝ))) := by
    rw [crossingParameter, hnum0_eq, hdet_eq]
  have hcp1 : crossingParameter n (1, j1) (0, j0) =
      Real.sqrt 3 * Real.sin (2 * Real.pi * ((12 * (j0.val : ℤ) - 5 * (n : ℤ) : ℤ) : ℝ) / (2 * ((6 * n : ℕ) : ℝ))) /
      Real.sin (2 * Real.pi * ((4 * (n : ℤ) + 12 * ((j1.val : ℤ) - (j0.val : ℤ)) : ℤ) : ℝ) / (2 * ((6 * n : ℕ) : ℝ))) := by
    rw [crossingParameter, hnum1_eq, hdet_sr, hdet_eq, neg_div_neg_eq]
  unfold offsideCross
  simp only [h0_5, h0_7, h1_5, h1_7, ne_eq, not_false_eq_true, true_and]
  rw [hdet_eq, hcp0, hcp1]
  set sA := Real.sin (2 * Real.pi * ((12 * (j0.val : ℤ) - 5 * (n : ℤ) : ℤ) : ℝ) / (2 * ((6 * n : ℕ) : ℝ)))
  set sB := Real.sin (2 * Real.pi * ((12 * (j1.val : ℤ) - (n : ℤ) : ℤ) : ℝ) / (2 * ((6 * n : ℕ) : ℝ)))
  set sD := Real.sin (2 * Real.pi * ((4 * (n : ℤ) + 12 * ((j1.val : ℤ) - (j0.val : ℤ)) : ℤ) : ℝ) / (2 * ((6 * n : ℕ) : ℝ)))
  constructor
  · rintro (⟨hA1, hA2, hB1, hB2, hD1, hD2⟩ | ⟨hA1, hA2, hB1, hB2, hD1, hD2⟩)
    · have hsA : 0 < sA := hA.1.mpr ⟨hA1, by omega⟩
      have hsB : 0 < sB := hB.1.mpr ⟨hB1, by omega⟩
      have hsD : 0 < sD := hD.1.mpr ⟨hD1, by omega⟩
      exact ⟨hsD.ne', div_pos (mul_pos hsq3 hsB) hsD, div_pos (mul_pos hsq3 hsA) hsD⟩
    · have hsA : sA < 0 := hA.2.1.mpr ⟨by omega, hA2⟩
      have hsB : sB < 0 := hB.2.1.mpr ⟨by omega, hB2⟩
      have hsD : sD < 0 := hD.2.1.mpr ⟨by omega, hD2⟩
      exact ⟨hsD.ne, div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hsq3 hsB) hsD,
        div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hsq3 hsA) hsD⟩
  · rintro ⟨hsDne, hposB, hposA⟩
    rcases lt_or_gt_of_ne hsDne with hsDneg | hsDpos
    · right
      have hsBneg : sB < 0 := by
        have : Real.sqrt 3 * sB < 0 := by
          by_contra h; push Not at h
          linarith [div_nonpos_of_nonneg_of_nonpos h (le_of_lt hsDneg)]
        nlinarith
      have hsAneg : sA < 0 := by
        have : Real.sqrt 3 * sA < 0 := by
          by_contra h; push Not at h
          linarith [div_nonpos_of_nonneg_of_nonpos h (le_of_lt hsDneg)]
        nlinarith
      have ⟨hA1, hA2⟩ := hA.2.1.mp hsAneg
      have ⟨hB1, hB2⟩ := hB.2.1.mp hsBneg
      have ⟨hD1, hD2⟩ := hD.2.1.mp hsDneg
      exact ⟨by omega, hA2, by omega, hB2, by omega, hD2⟩
    · left
      have hsBpos : 0 < sB := by
        have := (div_pos_iff_of_pos_right hsDpos).mp hposB
        nlinarith
      have hsApos : 0 < sA := by
        have := (div_pos_iff_of_pos_right hsDpos).mp hposA
        nlinarith
      have ⟨hA1, hA2⟩ := hA.1.mp hsApos
      have ⟨hB1, hB2⟩ := hB.1.mp hsBpos
      have ⟨hD1, hD2⟩ := hD.1.mp hsDpos
      exact ⟨hA1, by omega, hB1, by omega, hD1, by omega⟩

lemma rayPoint_zero_hits_open_side_iff {n : ℕ} (hn : 0 < n) (j0 j1 : Fin n)
    (h0_7 : 12 * j0.val = 7 * n) :
    (determinant n (0, j0) (1, j1) ≠ 0 ∧
      0 < crossingParameter n (0, j0) (1, j1) ∧
      crossingParameter n (0, j0) (1, j1) < Real.sqrt 3 ∧
      0 < crossingParameter n (1, j1) (0, j0)) ↔
    5 * n < 12 * j1.val ∧ 12 * j1.val < 7 * n := by
  have hm : 0 < 6 * n := by omega
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h2m : (2 * ((6 * n : ℕ) : ℤ)) = 12 * (n : ℤ) := by push_cast; ring
  have hdet_eq := det_01 n j0 j1
  have hnum0_eq := num0_01 n j1
  have hnum1_eq := num1_01 n j0
  have hdet_sr : determinant n (1, j1) (0, j0) = -determinant n (0, j0) (1, j1) := cross_antisymm _ _
  have h0Z : 12 * (j0.val : ℤ) = 7 * (n : ℤ) := by exact_mod_cast h0_7
  have h0R : 12 * (j0.val : ℝ) = 7 * (n : ℝ) := by exact_mod_cast h0_7
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  -- Compute sA (at j0 = 7n/12): sin(pi/3) = sqrt(3)/2 > 0
  have hsA : Real.sin (2 * Real.pi * ((12 * (j0.val : ℤ) - 5 * (n : ℤ) : ℤ) : ℝ) / (2 * ((6 * n : ℕ) : ℝ))) =
      Real.sqrt 3 / 2 := by
    have : 2 * Real.pi * ((12 * (j0.val : ℤ) - 5 * (n : ℤ) : ℤ) : ℝ) / (2 * ((6 * n : ℕ) : ℝ)) = Real.pi / 3 := by
      push_cast; rw [h0R]; field_simp [hnR]; ring
    rw [this, Real.sin_pi_div_three]
  -- sD = sin(2pi*j1/n - pi/2) = -cos(2pi*j1/n)
  set θ := 2 * Real.pi * (j1.val : ℝ) / (n : ℝ)
  have hD_ang : 2 * Real.pi * ((4 * (n : ℤ) + 12 * ((j1.val : ℤ) - (j0.val : ℤ)) : ℤ) : ℝ) / (2 * ((6 * n : ℕ) : ℝ)) =
      θ - Real.pi / 2 := by
    simp only [θ]; push_cast
    have h4 : 4 * (n : ℝ) + 12 * ((j1.val : ℝ) - (j0.val : ℝ)) = 12 * (j1.val : ℝ) - 3 * (n : ℝ) := by linarith [h0R]
    rw [h4]; field_simp [hnR]; ring
  have hB_ang : 2 * Real.pi * ((12 * (j1.val : ℤ) - (n : ℤ) : ℤ) : ℝ) / (2 * ((6 * n : ℕ) : ℝ)) =
      θ - Real.pi / 6 := by
    simp only [θ]; push_cast; field_simp [hnR]; ring
  have hsinD : determinant n (0, j0) (1, j1) = -Real.cos θ := by
    rw [hdet_eq, hD_ang, Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have hcp0 : crossingParameter n (0, j0) (1, j1) = Real.sqrt 3 * Real.sin (θ - Real.pi / 6) / (-Real.cos θ) := by
    rw [crossingParameter, hnum0_eq, hB_ang, hsinD]
  have hcp1 : crossingParameter n (1, j1) (0, j0) = Real.sqrt 3 * (Real.sqrt 3 / 2) / (-Real.cos θ) := by
    rw [crossingParameter, hnum1_eq, hsA, hdet_sr, hsinD, neg_div_neg_eq]
  -- Key identity: -cos θ - sin(θ - π/6) = sin(θ - 5π/6)!
  have hdiff_id : -Real.cos θ - Real.sin (θ - Real.pi / 6) = -Real.sin (θ + Real.pi / 6) := by
    rw [Real.sin_sub, Real.sin_add, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
  have hdiff_id2 : -Real.sin (θ + Real.pi / 6) = Real.sin (θ - 5 * Real.pi / 6) := by
    rw [show θ - 5 * Real.pi / 6 = (θ + Real.pi / 6) - Real.pi by ring, Real.sin_sub_pi]
  have hC_ang : θ - 5 * Real.pi / 6 =
      2 * Real.pi * ((12 * (j1.val : ℤ) - 5 * (n : ℤ) : ℤ) : ℝ) / (2 * ((6 * n : ℕ) : ℝ)) := by
    simp only [θ]; push_cast; field_simp [hnR]; ring
  have hB_sign := sin_two_pi_div_sign hm (12 * (j1.val : ℤ) - (n : ℤ))
  have hC_sign := sin_two_pi_div_sign hm (12 * (j1.val : ℤ) - 5 * (n : ℤ))
  have hD_sign := sin_two_pi_div_sign hm (12 * (j1.val : ℤ) - 3 * (n : ℤ))
  rw [h2m] at hB_sign hC_sign hD_sign
  have hD_ang2 : θ - Real.pi / 2 =
      2 * Real.pi * ((12 * (j1.val : ℤ) - 3 * (n : ℤ) : ℤ) : ℝ) / (2 * ((6 * n : ℕ) : ℝ)) := by
    simp only [θ]; push_cast; field_simp [hnR]; ring
  have hD_eq2 : -Real.cos θ = Real.sin (2 * Real.pi * ((12 * (j1.val : ℤ) - 3 * (n : ℤ) : ℤ) : ℝ) / (2 * ((6 * n : ℕ) : ℝ))) := by
    rw [← hD_ang2, ← hD_ang, ← hdet_eq, hsinD]
  rw [hsinD, hcp0, hcp1]
  have hjlt : j1.val < n := j1.isLt
  constructor
  · rintro ⟨hncos, h0lt, hlt3, h1lt⟩
    have hposD : 0 < -Real.cos θ := by
      have hnum : 0 < Real.sqrt 3 * (Real.sqrt 3 / 2) := by positivity
      exact (div_pos_iff_of_pos_left hnum).mp h1lt
    have hposB : 0 < Real.sin (θ - Real.pi / 6) := by
      have := (div_pos_iff_of_pos_right hposD).mp h0lt
      nlinarith
    have hposC : 0 < Real.sin (θ - 5 * Real.pi / 6) := by
      rw [← hdiff_id2, ← hdiff_id]
      have h1 : Real.sqrt 3 * Real.sin (θ - Real.pi / 6) < Real.sqrt 3 * (-Real.cos θ) :=
        (div_lt_iff₀ hposD).mp hlt3
      nlinarith
    rw [hB_ang] at hB_sign
    rw [← hC_ang] at hC_sign
    rw [← hD_eq2] at hD_sign
    have ⟨hB1, hB2⟩ := hB_sign.1.mp hposB
    have ⟨hC1, hC2⟩ := hC_sign.1.mp hposC
    have ⟨hD1, hD2⟩ := hD_sign.1.mp hposD
    -- From 0 < (12*j1 - n) % 12n < 6n, 0 < (12*j1 - 5n) % 12n < 6n, and 0 <= j1 < n:
    -- 12*j1 - 5n must be > 0 (otherwise (12*j1 - 5n) % 12n = 12*j1 + 7n >= 7n > 6n!),
    -- and 12*j1 - n must be < 6n (i.e. 12*j1 < 7n)!
    have h5lt : 5 * (n : ℤ) < 12 * (j1.val : ℤ) := by
      by_contra hle
      by_cases heq : 12 * (j1.val : ℤ) = 5 * (n : ℤ)
      · rw [heq, sub_self, Int.zero_emod] at hC1; omega
      · have hmod : (12 * (j1.val : ℤ) - 5 * (n : ℤ)) % (12 * (n : ℤ)) = 12 * (j1.val : ℤ) + 7 * (n : ℤ) := by
          have : 12 * (j1.val : ℤ) - 5 * (n : ℤ) = (12 * (j1.val : ℤ) + 7 * (n : ℤ)) + (-1) * (12 * (n : ℤ)) := by ring
          rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
    have hlt7 : 12 * (j1.val : ℤ) < 7 * (n : ℤ) := by
      have hmod : (12 * (j1.val : ℤ) - (n : ℤ)) % (12 * (n : ℤ)) = 12 * (j1.val : ℤ) - (n : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      omega
    exact ⟨by omega, by omega⟩
  · rintro ⟨h5, h7⟩
    have hBmod : (12 * (j1.val : ℤ) - (n : ℤ)) % (12 * (n : ℤ)) = 12 * (j1.val : ℤ) - (n : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have hCmod : (12 * (j1.val : ℤ) - 5 * (n : ℤ)) % (12 * (n : ℤ)) = 12 * (j1.val : ℤ) - 5 * (n : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have hDmod : (12 * (j1.val : ℤ) - 3 * (n : ℤ)) % (12 * (n : ℤ)) = 12 * (j1.val : ℤ) - 3 * (n : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have hposB : 0 < Real.sin (θ - Real.pi / 6) := by
      rw [← hB_ang]; exact hB_sign.1.mpr ⟨by omega, by omega⟩
    have hposC : 0 < Real.sin (θ - 5 * Real.pi / 6) := by
      rw [hC_ang]; exact hC_sign.1.mpr ⟨by omega, by omega⟩
    have hposD : 0 < -Real.cos θ := by
      rw [hD_eq2]; exact hD_sign.1.mpr ⟨by omega, by omega⟩
    refine ⟨hposD.ne', div_pos (mul_pos hsq3 hposB) hposD, ?_, div_pos (by positivity) hposD⟩
    rw [div_lt_iff₀ hposD]
    have : Real.sin (θ - Real.pi / 6) < -Real.cos θ := by linarith [hdiff_id, hdiff_id2, hposC]
    nlinarith

/-! ### Part 2D: 3x3 concurrence determinant = `(√3 / 2) * (sin x + sin y + sin z)` (H5) -/

lemma det3_eq_sin_sum (θ0 θ1 θ2 : ℝ) :
    let d0 := unitVector θ0
    let d1 := unitVector (2 * Real.pi / 3 + θ1)
    let d2 := unitVector (4 * Real.pi / 3 + θ2)
    d0.2 * ((-d1.1) * Real.sin θ2 - Real.sin θ1 * (-d2.1))
    - (-d0.1) * (d1.2 * Real.sin θ2 - Real.sin θ1 * d2.2)
    + Real.sin θ0 * (d1.2 * (-d2.1) - (-d1.1) * d2.2) =
    (Real.sqrt 3 / 2) * (Real.sin (θ0 + θ1 - θ2) + Real.sin (θ0 - θ1 + θ2) + Real.sin (-θ0 + θ1 + θ2)) := by
  dsimp only
  simp only [unitVector, Real.cos_add, Real.sin_add, Real.sin_sub, Real.cos_sub,
    Real.sin_neg, Real.cos_neg, cos_two_pi_div_three, sin_two_pi_div_three,
    cos_four_pi_div_three, sin_four_pi_div_three]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf; rw [h3]; ring

lemma line_eq_of_rayPoint (n : ℕ) (r : Ray n) (t : ℝ) :
    let Q := rayPoint n r t
    let d := direction n r
    Q.1 * d.2 - Q.2 * d.1 = Real.sin (2 * Real.pi * (r.2.val : ℝ) / (n : ℝ)) := by
  dsimp only
  have h1 : cross (rayPoint n r t) (direction n r) = cross (startPoint r.1) (direction n r) := by
    rw [rayPoint, cross_add_left, cross_smul_left, cross_self, mul_zero, add_zero]
  change cross (rayPoint n r t) (direction n r) = _
  rw [h1, startPoint, direction, cross_unitVector]
  congr 1; ring

lemma triple_concurrent_iff {n : ℕ} (hn : 0 < n) (j0 j1 j2 : Fin n)
    (h01 : offsideCross n j0.val j1.val)
    (h12 : offsideCross n j1.val j2.val)
    (_h20 : offsideCross n j2.val j0.val) :
    (∃ Q : Point, (∃ t0 > 0, rayPoint n (0, j0) t0 = Q) ∧
                  (∃ t1 > 0, rayPoint n (1, j1) t1 = Q) ∧
                  (∃ t2 > 0, rayPoint n (2, j2) t2 = Q)) ↔
    Real.sin (2 * Real.pi * (((j0.val : ℤ) + j1.val - j2.val : ℤ) : ℝ) / (n : ℝ)) +
    Real.sin (2 * Real.pi * (((j0.val : ℤ) - j1.val + j2.val : ℤ) : ℝ) / (n : ℝ)) +
    Real.sin (2 * Real.pi * ((-(j0.val : ℤ) + j1.val + j2.val : ℤ) : ℝ) / (n : ℝ)) = 0 := by
  have hsq3 : Real.sqrt 3 / 2 ≠ 0 := by positivity
  set θ0 := 2 * Real.pi * (j0.val : ℝ) / (n : ℝ)
  set θ1 := 2 * Real.pi * (j1.val : ℝ) / (n : ℝ)
  set θ2 := 2 * Real.pi * (j2.val : ℝ) / (n : ℝ)
  have hd0 : direction n (0, j0) = unitVector θ0 := by
    simp only [direction, θ0, Fin.val_zero, Nat.cast_zero, zero_div, zero_add]; congr 1; ring
  have hd1 : direction n (1, j1) = unitVector (2 * Real.pi / 3 + θ1) := by
    simp only [direction, θ1, Fin.val_one, Nat.cast_one]; congr 1; ring
  have hd2 : direction n (2, j2) = unitVector (4 * Real.pi / 3 + θ2) := by
    simp only [direction, θ2]; congr 1; norm_num; ring
  have hsum_ang :
      Real.sin (θ0 + θ1 - θ2) + Real.sin (θ0 - θ1 + θ2) + Real.sin (-θ0 + θ1 + θ2) =
      Real.sin (2 * Real.pi * (((j0.val : ℤ) + j1.val - j2.val : ℤ) : ℝ) / (n : ℝ)) +
      Real.sin (2 * Real.pi * (((j0.val : ℤ) - j1.val + j2.val : ℤ) : ℝ) / (n : ℝ)) +
      Real.sin (2 * Real.pi * ((-(j0.val : ℤ) + j1.val + j2.val : ℤ) : ℝ) / (n : ℝ)) := by
    simp only [θ0, θ1, θ2]; congr 1 <;> [congr 1; skip] <;> congr 1 <;> (push_cast; ring)
  have hdet_id := det3_eq_sin_sum θ0 θ1 θ2
  rw [← hd0, ← hd1, ← hd2, hsum_ang] at hdet_id
  -- Extract crossing facts for (0,1) and (1,2)
  have hc01 := (offsideCross_iff_crossing hn j0 j1 h01.1 h01.2.1 h01.2.2.1 h01.2.2.2.1).mp h01
  have hc12_0 := (offsideCross_iff_crossing hn j1 j2 h12.1 h12.2.1 h12.2.2.1 h12.2.2.2.1).mp h12
  have hc12 : determinant n (1, j1) (2, j2) ≠ 0 ∧
      0 < crossingParameter n (1, j1) (2, j2) ∧ 0 < crossingParameter n (2, j2) (1, j1) := by
    change determinant n (rotRay (0, j1)) (rotRay (1, j2)) ≠ 0 ∧
      0 < crossingParameter n (rotRay (0, j1)) (rotRay (1, j2)) ∧
      0 < crossingParameter n (rotRay (1, j2)) (rotRay (0, j1))
    rw [determinant_rot, crossingParameter_rot, crossingParameter_rot]
    exact hc12_0
  constructor
  · rintro ⟨Q, ⟨t0, _, rfl⟩, ⟨t1, _, ht1⟩, ⟨t2, _, ht2⟩⟩
    have e0 := line_eq_of_rayPoint n (0, j0) t0
    have e1 := line_eq_of_rayPoint n (1, j1) t1
    have e2 := line_eq_of_rayPoint n (2, j2) t2
    rw [ht1] at e1; rw [ht2] at e2
    dsimp only at e0 e1 e2
    have hdet0 : (direction n (0, j0)).2 * ((-(direction n (1, j1)).1) * Real.sin θ2 - Real.sin θ1 * (-(direction n (2, j2)).1))
      - (-(direction n (0, j0)).1) * ((direction n (1, j1)).2 * Real.sin θ2 - Real.sin θ1 * (direction n (2, j2)).2)
      + Real.sin θ0 * ((direction n (1, j1)).2 * (-(direction n (2, j2)).1) - (-(direction n (1, j1)).1) * (direction n (2, j2)).2) = 0 := by
      simp only [θ0, θ1, θ2]
      linear_combination
        ((direction n (1, j1)).2 * (direction n (2, j2)).1 - (direction n (1, j1)).1 * (direction n (2, j2)).2) * e0 -
        ((direction n (0, j0)).2 * (direction n (2, j2)).1 - (direction n (0, j0)).1 * (direction n (2, j2)).2) * e1 +
        ((direction n (0, j0)).2 * (direction n (1, j1)).1 - (direction n (0, j0)).1 * (direction n (1, j1)).2) * e2
    rw [hdet_id] at hdet0
    exact (mul_eq_zero.mp hdet0).resolve_left hsq3
  · intro hsin0
    rw [hsin0, mul_zero] at hdet_id
    set Q := rayPoint n (0, j0) (crossingParameter n (0, j0) (1, j1))
    have hQ1 : rayPoint n (1, j1) (crossingParameter n (1, j1) (0, j0)) = Q :=
      (rayPoint_crossing_eq hc01.1).symm
    have e0 := line_eq_of_rayPoint n (0, j0) (crossingParameter n (0, j0) (1, j1))
    have e1 := line_eq_of_rayPoint n (1, j1) (crossingParameter n (1, j1) (0, j0))
    rw [hQ1] at e1
    dsimp only at e0 e1
    have hdet01 : (direction n (0, j0)).1 * (direction n (1, j1)).2 -
        (direction n (0, j0)).2 * (direction n (1, j1)).1 ≠ 0 := hc01.1
    have e2 : Q.1 * (direction n (2, j2)).2 - Q.2 * (direction n (2, j2)).1 = Real.sin θ2 := by
      have hlin : ((direction n (0, j0)).1 * (direction n (1, j1)).2 -
          (direction n (0, j0)).2 * (direction n (1, j1)).1) *
          (Q.1 * (direction n (2, j2)).2 - Q.2 * (direction n (2, j2)).1 - Real.sin θ2) = 0 := by
        simp only [θ0, θ1, θ2] at hdet_id ⊢
        linear_combination
          ((direction n (1, j1)).2 * (direction n (2, j2)).1 - (direction n (1, j1)).1 * (direction n (2, j2)).2) * e0 -
          ((direction n (0, j0)).2 * (direction n (2, j2)).1 - (direction n (0, j0)).1 * (direction n (2, j2)).2) * e1 -
          hdet_id
      linarith [(mul_eq_zero.mp hlin).resolve_left hdet01]
    have hpar : cross (Q - startPoint 2) (direction n (2, j2)) = 0 := by
      have hsp2 : cross (startPoint 2) (direction n (2, j2)) = Real.sin θ2 := by
        rw [startPoint, direction, cross_unitVector]; congr 1; simp only [θ2]; ring
      rw [cross_sub_left, hsp2]
      change Q.1 * (direction n (2, j2)).2 - Q.2 * (direction n (2, j2)).1 - Real.sin θ2 = 0
      linarith
    set d2 := direction n (2, j2)
    set t2 := (Q.1 - (startPoint 2).1) * d2.1 + (Q.2 - (startPoint 2).2) * d2.2
    have hQ2 : rayPoint n (2, j2) t2 = Q := by
      have hsq : d2.1 ^ 2 + d2.2 ^ 2 = 1 := by rw [show d2 = unitVector _ from hd2]; exact unitVector_sq_sum _
      simp only [cross, Prod.fst_sub, Prod.snd_sub] at hpar
      apply Prod.ext
      · change (startPoint 2).1 + t2 * d2.1 = Q.1
        dsimp only [t2]; linear_combination (Q.1 - (startPoint 2).1) * hsq - d2.2 * hpar
      · change (startPoint 2).2 + t2 * d2.2 = Q.2
        dsimp only [t2]; linear_combination (Q.2 - (startPoint 2).2) * hsq + d2.1 * hpar
    have ht2eq : t2 = crossingParameter n (2, j2) (1, j1) :=
      ((rayPoint_eq_iff_unique hc12.1 (crossingParameter n (1, j1) (0, j0)) t2).mp (hQ1.trans hQ2.symm)).2
    exact ⟨Q, ⟨_, hc01.2.1, rfl⟩, ⟨_, hc01.2.2, hQ1⟩, ⟨t2, ht2eq ▸ hc12.2.2, hQ2⟩⟩

/-! ### Part 2E: Inclusion-exclusion decomposition of `finiteVertices n` -/

lemma direction_same_vertex_inj {n : ℕ} (hn : 0 < n) (i : Fin 3) {j1 j2 : Fin n}
    (h : direction n (i, j1) = direction n (i, j2)) : j1 = j2 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [direction, direction, unitVector_eq_iff] at h
  rcases h with ⟨k, hk⟩
  have h1 : (j2.val : ℝ) = (j1.val : ℝ) + (n : ℝ) * (k : ℝ) := by
    have hm := congrArg (· * (n : ℝ)) hk
    field_simp [hnR] at hm
    linarith
  have hZ : (j2.val : ℤ) = (j1.val : ℤ) + (n : ℤ) * k := by exact_mod_cast h1
  have hlt1 : j1.val < n := j1.isLt
  have hlt2 : j2.val < n := j2.isLt
  have hk0 : k = 0 := by nlinarith
  subst hk0; simp at hZ
  exact Fin.ext (by omega)

lemma rayPoint_same_vertex_inj {n : ℕ} (hn : 0 < n) (i : Fin 3) {j1 j2 : Fin n} {t1 t2 : ℝ}
    (ht1 : 0 < t1) (ht2 : 0 < t2) (heq : rayPoint n (i, j1) t1 = rayPoint n (i, j2) t2) :
    j1 = j2 ∧ t1 = t2 := by
  have hsub : t1 • direction n (i, j1) = t2 • direction n (i, j2) := by
    simp only [rayPoint] at heq
    apply Prod.ext
    · have := congrArg Prod.fst heq; dsimp at this ⊢; linarith
    · have := congrArg Prod.snd heq; dsimp at this ⊢; linarith
  rw [direction, direction, smul_unitVector_eq_iff ht1 ht2] at hsub
  exact ⟨direction_same_vertex_inj hn i hsub.2, hsub.1⟩

lemma rayPoint_eq_own_startPoint_iff {n : ℕ} (r : Ray n) (t : ℝ) :
    rayPoint n r t = startPoint r.1 ↔ t = 0 := by
  constructor
  · intro h
    have h0 : t • direction n r = (0 : Point) := by
      simp only [rayPoint] at h
      apply Prod.ext
      · have := congrArg Prod.fst h; dsimp at this ⊢; linarith
      · have := congrArg Prod.snd h; dsimp at this ⊢; linarith
    have hsq : t ^ 2 * ((direction n r).1 ^ 2 + (direction n r).2 ^ 2) = 0 := by
      have hf := congrArg Prod.fst h0; have hs := congrArg Prod.snd h0
      dsimp at hf hs; nlinarith
    rw [direction, unitVector_sq_sum, mul_one] at hsq
    exact sq_eq_zero_iff.mp hsq
  · rintro rfl; simp [rayPoint]

lemma openSegment_disjoint_from_other_sides {t : ℝ} (ht0 : 0 < t) (ht3 : t < Real.sqrt 3) :
    let Q := startPoint 0 + t • unitVector (7 * Real.pi / 6)
    cross (Q - startPoint 0) (unitVector (5 * Real.pi / 6)) ≠ 0 ∧
    cross (Q - startPoint 1) (unitVector (2 * Real.pi / 3 + 5 * Real.pi / 6)) ≠ 0 ∧
    Q ≠ startPoint 0 ∧ Q ≠ startPoint 1 ∧ Q ≠ startPoint 2 := by
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [add_sub_cancel_left, cross_smul_left, cross_unitVector]
    rw [show 5 * Real.pi / 6 - 7 * Real.pi / 6 = -(Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_div_three]
    nlinarith
  · have h01 : startPoint 0 - startPoint 1 = - (Real.sqrt 3 • unitVector (5 * Real.pi / 6)) := by
      rw [← startPoint_one_sub_zero]; simp
    have hQ : startPoint 0 + t • unitVector (7 * Real.pi / 6) - startPoint 1 =
        (startPoint 0 - startPoint 1) + t • unitVector (7 * Real.pi / 6) := by
      apply Prod.ext <;> simp <;> ring
    rw [hQ, cross_add_left, cross_smul_left, h01,
      show -(Real.sqrt 3 • unitVector (5 * Real.pi / 6)) = (-Real.sqrt 3) • unitVector (5 * Real.pi / 6) by simp,
      cross_smul_left, cross_unitVector, cross_unitVector]
    rw [show 2 * Real.pi / 3 + 5 * Real.pi / 6 - 5 * Real.pi / 6 = 2 * Real.pi / 3 by ring,
      show 2 * Real.pi / 3 + 5 * Real.pi / 6 - 7 * Real.pi / 6 = Real.pi / 3 by ring,
      sin_two_pi_div_three, Real.sin_pi_div_three]
    nlinarith
  · intro h
    have : t • unitVector (7 * Real.pi / 6) = (0 : Point) := by
      apply Prod.ext
      · have := congrArg Prod.fst h; dsimp at this ⊢; linarith
      · have := congrArg Prod.snd h; dsimp at this ⊢; linarith
    have hsq := unitVector_sq_sum (7 * Real.pi / 6)
    have hf := congrArg Prod.fst this; have hs := congrArg Prod.snd this; dsimp at hf hs
    have h1 := (mul_eq_zero.mp hf).resolve_left ht0.ne'
    have h2 := (mul_eq_zero.mp hs).resolve_left ht0.ne'
    nlinarith
  · intro h
    have hsub : t • unitVector (7 * Real.pi / 6) = startPoint 1 - startPoint 0 := by
      rw [← h]; simp
    rw [startPoint_one_sub_zero, smul_unitVector_eq_iff ht0 hsq3] at hsub
    linarith
  · intro h
    have hsub : t • unitVector (7 * Real.pi / 6) = startPoint 2 - startPoint 0 := by
      rw [← h]; simp
    rw [startPoint_two_sub_zero, smul_unitVector_eq_iff ht0 hsq3] at hsub
    linarith

def p01OffSet (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => offsideCross n p.1.val p.2.val

noncomputable def tripleOffSet (n : ℕ) : Finset (Fin n × Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun t =>
    offsideCross n t.1.val t.2.1.val ∧
    offsideCross n t.2.1.val t.2.2.val ∧
    offsideCross n t.2.2.val t.1.val ∧
    Real.sin (2 * Real.pi * (((t.1.val : ℤ) + t.2.1.val - t.2.2.val : ℤ) : ℝ) / (n : ℝ)) +
    Real.sin (2 * Real.pi * (((t.1.val : ℤ) - t.2.1.val + t.2.2.val : ℤ) : ℝ) / (n : ℝ)) +
    Real.sin (2 * Real.pi * ((-(t.1.val : ℤ) + t.2.1.val + t.2.2.val : ℤ) : ℝ) / (n : ℝ)) = 0

lemma isCrossing_same_vertex_eq_startPoint {n : ℕ} {i : Fin 3} {j1 j2 : Fin n}
    (_ : isCrossing n (i, j1) (i, j2)) :
    rayPoint n (i, j1) (crossingParameter n (i, j1) (i, j2)) = startPoint i := by
  have hcp : crossingParameter n (i, j1) (i, j2) = 0 := by
    simp [crossingParameter, cross]
  rw [hcp]; simp [rayPoint]

lemma isCrossing_symm {n : ℕ} {r s : Ray n} (h : isCrossing n r s) : isCrossing n s r := by
  refine ⟨?_, h.2.2, h.2.1⟩
  rw [determinant, cross_antisymm]; exact neg_ne_zero.mpr h.1

section FinCount
open scoped Classical

noncomputable def VstartSet : Finset Point :=
  (Finset.univ : Finset (Fin 3)).image startPoint

noncomputable def side02Set (n : ℕ) : Finset Point :=
  if h12 : 12 ∣ n then
    if h0 : 0 < n then
      let j0 : Fin n := ⟨7 * (n / 12), by omega⟩
      ((Finset.univ : Finset (Fin n)).filter (fun j1 => 5 * n < 12 * j1.val ∧ 12 * j1.val < 7 * n)).image
        (fun j1 => rayPoint n (0, j0) (crossingParameter n (0, j0) (1, j1)))
    else ∅
  else ∅

noncomputable def side10Set (n : ℕ) : Finset Point := (side02Set n).image rot
noncomputable def side21Set (n : ℕ) : Finset Point := (side10Set n).image rot
noncomputable def VsideSet (n : ℕ) : Finset Point := side02Set n ∪ side10Set n ∪ side21Set n
noncomputable def VoffSet (n : ℕ) : Finset Point := finiteVertices n \ (VstartSet ∪ VsideSet n)

noncomputable def P3Set (n : ℕ) : Finset (Fin 3 × Fin n × Fin n) :=
  (Finset.univ : Finset (Fin 3)) ×ˢ p01OffSet n

noncomputable def ptOf (n : ℕ) : Fin 3 × Fin n × Fin n → Point := fun ⟨i, j0, j1⟩ =>
  rayPoint n (i, j0) (crossingParameter n (i, j0) (i + 1, j1))

noncomputable def ptOfTriple (n : ℕ) : Fin n × Fin n × Fin n → Point := fun ⟨j0, j1, _⟩ =>
  ptOf n (0, j0, j1)

noncomputable def V3Set (n : ℕ) : Finset Point := (tripleOffSet n).image (ptOfTriple n)

private lemma side02Set_spec {n : ℕ} (hn0 : 0 < n) :
    ∀ Q ∈ side02Set n, ∃ t : ℝ, 0 < t ∧ t < Real.sqrt 3 ∧
      Q = startPoint 0 + t • unitVector (7 * Real.pi / 6) := by
  intro Q hQ
  by_cases h12 : 12 ∣ n
  · simp only [side02Set, dif_pos h12, dif_pos hn0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
    rcases hQ with ⟨j1, ⟨h5, h7⟩, rfl⟩
    let j0 : Fin n := ⟨7 * (n / 12), by omega⟩
    have h07 : 12 * j0.val = 7 * n := by dsimp [j0]; omega
    have hc := (rayPoint_zero_hits_open_side_iff hn0 j0 j1 h07).mpr ⟨h5, h7⟩
    refine ⟨crossingParameter n (0, j0) (1, j1), hc.2.1, hc.2.2.1, ?_⟩
    simp only [rayPoint, direction]
    have h0R : 12 * (j0.val : ℝ) = 7 * (n : ℝ) := by exact_mod_cast h07
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    have hang : 2 * Real.pi * (((0 : Fin 3).val : ℝ) / 3 + (j0.val : ℝ) / (n : ℝ)) = 7 * Real.pi / 6 := by
      simp only [Fin.val_zero, Nat.cast_zero, zero_div, zero_add]
      field_simp [hnR]; linarith
    rw [hang]
  · simp [side02Set, dif_neg h12] at hQ

private lemma side02Set_card {n : ℕ} (hn0 : 0 < n) :
    (side02Set n).card = if 12 ∣ n then n / 6 - 1 else 0 := by
  split_ifs with h12
  · simp only [side02Set, dif_pos h12, dif_pos hn0]
    let j0 : Fin n := ⟨7 * (n / 12), by omega⟩
    have h07 : 12 * j0.val = 7 * n := by dsimp [j0]; omega
    have hinj : Set.InjOn (fun j1 : Fin n => rayPoint n (0, j0) (crossingParameter n (0, j0) (1, j1)))
        ↑((Finset.univ : Finset (Fin n)).filter (fun j1 => 5 * n < 12 * j1.val ∧ 12 * j1.val < 7 * n)) := by
      intro j1 hj1 j2 hj2 hEq
      have h1 := (Finset.mem_filter.mp hj1).2
      have h2 := (Finset.mem_filter.mp hj2).2
      have hc1 := (rayPoint_zero_hits_open_side_iff hn0 j0 j1 h07).mpr h1
      have hc2 := (rayPoint_zero_hits_open_side_iff hn0 j0 j2 h07).mpr h2
      dsimp only at hEq
      rw [rayPoint_crossing_eq hc1.1, rayPoint_crossing_eq hc2.1] at hEq
      exact (rayPoint_same_vertex_inj hn0 1 hc1.2.2.2 hc2.2.2.2 hEq).1
    rw [Finset.card_image_of_injOn hinj]
    rcases h12 with ⟨k, rfl⟩
    have hbij : ((Finset.univ : Finset (Fin (12 * k))).filter
        (fun j1 => 5 * (12 * k) < 12 * j1.val ∧ 12 * j1.val < 7 * (12 * k))).card =
        (Finset.Ioo (5 * k) (7 * k)).card := by
      refine Finset.card_bij (fun j1 _ => j1.val) ?_ ?_ ?_
      · intro j1 hj1; have := (Finset.mem_filter.mp hj1).2; exact Finset.mem_Ioo.mpr (by omega)
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm; have := Finset.mem_Ioo.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
    rw [hbij, Nat.card_Ioo]; omega
  · simp [side02Set, dif_neg h12]

private lemma VsideSet_props {n : ℕ} (hn0 : 0 < n) :
    (VsideSet n).card = (if 12 ∣ n then 3 * (n / 6 - 1) else 0) ∧
    Disjoint VstartSet (VsideSet n) ∧
    VsideSet n ⊆ finiteVertices n := by
  have hside02_spec := side02Set_spec hn0
  have hside02_card := side02Set_card hn0
  have hdisj_02_10 : Disjoint (side02Set n) (side10Set n) := by
    rw [Finset.disjoint_left]
    intro Q hQ02 hQ10
    obtain ⟨t, ht0, ht3, hQeq⟩ := hside02_spec Q hQ02
    rcases Finset.mem_image.mp hQ10 with ⟨Q', hQ', rfl⟩
    obtain ⟨t', ht0', ht3', hQ'eq⟩ := hside02_spec Q' hQ'
    have hrotQ : rot Q' = startPoint 1 + t' • unitVector (2 * Real.pi / 3 + 7 * Real.pi / 6) := by
      rw [hQ'eq, rot_add, rot_startPoint, rot_smul, rot_unitVector]; congr 2; ring
    have hcr0 : cross (rot Q' - startPoint 0) (unitVector (5 * Real.pi / 6)) = 0 := by
      have hu : unitVector (2 * Real.pi / 3 + 7 * Real.pi / 6) = - unitVector (5 * Real.pi / 6) := by
        apply Prod.ext
        · simp only [unitVector, Prod.fst_neg]; rw [show 2 * Real.pi / 3 + 7 * Real.pi / 6 = 5 * Real.pi / 6 + Real.pi by ring, Real.cos_add_pi]
        · simp only [unitVector, Prod.snd_neg]; rw [show 2 * Real.pi / 3 + 7 * Real.pi / 6 = 5 * Real.pi / 6 + Real.pi by ring, Real.sin_add_pi]
      rw [hrotQ, hu, show startPoint 1 + t' • (-unitVector (5 * Real.pi / 6)) - startPoint 0 =
        (startPoint 1 - startPoint 0) + (-t') • unitVector (5 * Real.pi / 6) by apply Prod.ext <;> simp <;> ring,
        startPoint_one_sub_zero, cross_add_left, cross_smul_left, cross_smul_left, cross_self]
      ring
    rw [hQeq] at hcr0
    exact (openSegment_disjoint_from_other_sides ht0 ht3).1 hcr0
  have hdisj_10_21 : Disjoint (side10Set n) (side21Set n) := by
    rw [Finset.disjoint_left]
    intro Q h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, hb, hEq⟩
    exact Finset.disjoint_left.mp hdisj_02_10 ha (rot_injective hEq ▸ hb)
  have hdisj_21_02 : Disjoint (side21Set n) (side02Set n) := by
    rw [Finset.disjoint_left]
    intro Q h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
    have hrotQ : rot (rot (rot b)) = b := rot_cube b
    have h2' : b ∈ side10Set n := by
      have : rot (rot (rot b)) ∈ (side02Set n).image rot := Finset.mem_image.mpr ⟨rot (rot b), h2, rfl⟩
      rw [hrotQ] at this; exact this
    exact Finset.disjoint_left.mp hdisj_02_10 hb h2'
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (side10Set n).card = (side02Set n).card := Finset.card_image_of_injective _ rot_injective
    have h2 : (side21Set n).card = (side02Set n).card := by rw [side21Set, Finset.card_image_of_injective _ rot_injective, h1]
    have hd1 : Disjoint (side02Set n ∪ side10Set n) (side21Set n) :=
      Finset.disjoint_union_left.mpr ⟨hdisj_21_02.symm, hdisj_10_21⟩
    rw [show VsideSet n = (side02Set n ∪ side10Set n) ∪ side21Set n from rfl,
      Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hdisj_02_10, h1, h2, hside02_card]
    split_ifs <;> omega
  · rw [Finset.disjoint_left]
    intro Q hQs hQside
    have hnot02 : ∀ P ∈ side02Set n, P ∉ VstartSet := by
      intro P hP hPs
      obtain ⟨t, ht0, ht3, hPeq⟩ := hside02_spec P hP
      have hspec := openSegment_disjoint_from_other_sides ht0 ht3
      rcases Finset.mem_image.mp hPs with ⟨i, _, hi⟩
      fin_cases i
      · exact hspec.2.2.1 (hPeq.symm.trans hi.symm)
      · exact hspec.2.2.2.1 (hPeq.symm.trans hi.symm)
      · exact hspec.2.2.2.2 (hPeq.symm.trans hi.symm)
    have hrotV : ∀ P, rot P ∈ VstartSet ↔ P ∈ VstartSet := by
      intro P; simp only [VstartSet, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩; refine ⟨i + 2, ?_⟩
        apply rot_injective; rw [rot_startPoint]; convert hi using 2; fin_cases i <;> decide
      · rintro ⟨i, hi⟩; exact ⟨i + 1, by rw [← rot_startPoint, hi]⟩
    simp only [VsideSet, Finset.mem_union] at hQside
    rcases hQside with (h02 | h10) | h21
    · exact hnot02 Q h02 hQs
    · rcases Finset.mem_image.mp h10 with ⟨P, hP, rfl⟩
      exact hnot02 P hP ((hrotV P).mp hQs)
    · rcases Finset.mem_image.mp h21 with ⟨P1, hP1, rfl⟩
      rcases Finset.mem_image.mp hP1 with ⟨P, hP, rfl⟩
      exact hnot02 P hP ((hrotV P).mp ((hrotV (rot P)).mp hQs))
  · have hrotFV : ∀ P ∈ finiteVertices n, rot P ∈ finiteVertices n := by
      intro P hP
      simp only [finiteVertices, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hP ⊢
      rcases hP with ⟨i, rfl⟩ | ⟨⟨r, s⟩, hcr, rfl⟩
      · exact Or.inl ⟨i + 1, (rot_startPoint i).symm⟩
      · refine Or.inr ⟨⟨rotRay r, rotRay s⟩, (isCrossing_rot n r s).mpr hcr, ?_⟩
        rw [crossingParameter_rot, rot_rayPoint]
    have h02sub : side02Set n ⊆ finiteVertices n := by
      intro Q hQ
      by_cases h12 : 12 ∣ n
      · simp only [side02Set, dif_pos h12, dif_pos hn0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
        rcases hQ with ⟨j1, ⟨h5, h7⟩, rfl⟩
        let j0 : Fin n := ⟨7 * (n / 12), by omega⟩
        have h07 : 12 * j0.val = 7 * n := by dsimp [j0]; omega
        have hc := (rayPoint_zero_hits_open_side_iff hn0 j0 j1 h07).mpr ⟨h5, h7⟩
        have hisc : isCrossing n (0, j0) (1, j1) := by
          refine ⟨hc.1, (onStoppedRay_iff hn0 _ _).mpr ⟨le_of_lt hc.2.1, fun _ => le_of_lt hc.2.2.1⟩,
            (onStoppedRay_iff hn0 _ _).mpr ⟨le_of_lt hc.2.2.2, fun hbad => False.elim (by dsimp at hbad; omega)⟩⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨(0, j0), (1, j1)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hisc⟩, rfl⟩)
      · simp [side02Set, dif_neg h12] at hQ
    intro Q hQ
    simp only [VsideSet, Finset.mem_union] at hQ
    rcases hQ with (h02 | h10) | h21
    · exact h02sub h02
    · rcases Finset.mem_image.mp h10 with ⟨P, hP, rfl⟩; exact hrotFV P (h02sub hP)
    · rcases Finset.mem_image.mp h21 with ⟨P1, hP1, rfl⟩
      rcases Finset.mem_image.mp hP1 with ⟨P, hP, rfl⟩
      exact hrotFV _ (hrotFV P (h02sub hP))

private lemma ptOf_mem_VoffSet {n : ℕ} (hn0 : 0 < n) :
    ∀ x ∈ P3Set n, ptOf n x ∈ VoffSet n := by
  have hside02_spec := side02Set_spec hn0
  rintro ⟨i, j0, j1⟩ hx
  have hcr : offsideCross n j0.val j1.val := (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2
  have hc0 := (offsideCross_iff_crossing hn0 j0 j1 hcr.1 hcr.2.1 hcr.2.2.1 hcr.2.2.2.1).mp hcr
  have hci : determinant n (i, j0) (i + 1, j1) ≠ 0 ∧
      0 < crossingParameter n (i, j0) (i + 1, j1) ∧
      0 < crossingParameter n (i + 1, j1) (i, j0) := by
    fin_cases i
    · exact hc0
    · change determinant n (rotRay (0, j0)) (rotRay (1, j1)) ≠ 0 ∧
        0 < crossingParameter n (rotRay (0, j0)) (rotRay (1, j1)) ∧
        0 < crossingParameter n (rotRay (1, j1)) (rotRay (0, j0))
      rw [determinant_rot, crossingParameter_rot, crossingParameter_rot]; exact hc0
    · change determinant n (rotRay (rotRay (0, j0))) (rotRay (rotRay (1, j1))) ≠ 0 ∧
        0 < crossingParameter n (rotRay (rotRay (0, j0))) (rotRay (rotRay (1, j1))) ∧
        0 < crossingParameter n (rotRay (rotRay (1, j1))) (rotRay (rotRay (0, j0)))
      rw [determinant_rot, determinant_rot, crossingParameter_rot, crossingParameter_rot,
        crossingParameter_rot, crossingParameter_rot]; exact hc0
  have hisc : isCrossing n (i, j0) (i + 1, j1) :=
    ⟨hci.1, (onStoppedRay_iff hn0 _ _).mpr ⟨le_of_lt hci.2.1, fun hbad => False.elim (by rcases hbad with h | h; exact hcr.1 h; exact hcr.2.1 h)⟩,
     (onStoppedRay_iff hn0 _ _).mpr ⟨le_of_lt hci.2.2, fun hbad => False.elim (by rcases hbad with h | h; exact hcr.2.2.1 h; exact hcr.2.2.2.1 h)⟩⟩
  have hmemFV : ptOf n (i, j0, j1) ∈ finiteVertices n :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨(i, j0), (i + 1, j1)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hisc⟩, rfl⟩)
  have hnotStart : ptOf n (i, j0, j1) ∉ VstartSet := by
    intro hs
    rcases Finset.mem_image.mp hs with ⟨k, _, hk⟩
    by_cases hki : k = i
    · subst hki
      have := (rayPoint_eq_own_startPoint_iff (k, j0) _).mp hk.symm
      linarith [hci.2.1]
    · have hesc : escapes n (i, j0) := (escapes_iff hn0 (i, j0)).mpr ⟨hcr.1, hcr.2.1⟩
      exact hesc k _ hki hci.2.1 hk.symm
  have hnotSide : ptOf n (i, j0, j1) ∉ VsideSet n := by
    have hnot02_of : ∀ (a : Fin 3) (ja : Fin n) (t : ℝ), 0 < t →
        12 * ja.val ≠ 5 * n → 12 * ja.val ≠ 7 * n →
        (a = 0 ∨ a = 2) → rayPoint n (a, ja) t ∉ side02Set n := by
      intro a ja t ht h5 h7 ha hmem
      obtain ⟨u, hu0, hu3, hQeq⟩ := hside02_spec _ hmem
      rcases ha with rfl | rfl
      · have hsub : t • direction n (0, ja) = u • unitVector (7 * Real.pi / 6) := by
          simp only [rayPoint] at hQeq
          apply Prod.ext
          · have := congrArg Prod.fst hQeq; dsimp at this ⊢; linarith
          · have := congrArg Prod.snd hQeq; dsimp at this ⊢; linarith
        rw [direction, smul_unitVector_eq_iff ht hu0, unitVector_eq_iff] at hsub
        rcases hsub.2 with ⟨k, hk⟩
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
        have hm : 7 * (n : ℝ) = 12 * (ja.val : ℝ) + 12 * (n : ℝ) * (k : ℝ) := by
          have h1 := congrArg (· * (12 * (n : ℝ))) hk
          simp only [Fin.val_zero, Nat.cast_zero, zero_div, zero_add] at h1
          field_simp [hnR] at h1
          linarith
        have hZ : (7 * n : ℤ) = 12 * (ja.val : ℤ) + 12 * (n : ℤ) * k := by exact_mod_cast hm
        have hlt := ja.isLt
        have hk0 : k = 0 := by nlinarith
        subst hk0; simp at hZ
        exact h7 (by omega)
      · have hsub : t • direction n (2, ja) = (Real.sqrt 3 - u) • unitVector (4 * Real.pi / 3 + 5 * Real.pi / 6) := by
          have h02 : startPoint 0 - startPoint 2 = Real.sqrt 3 • unitVector (4 * Real.pi / 3 + 5 * Real.pi / 6) := by
            have hneg : unitVector (4 * Real.pi / 3 + 5 * Real.pi / 6) = -unitVector (7 * Real.pi / 6) := by
              apply Prod.ext
              · simp only [unitVector, Prod.fst_neg]; rw [show 4 * Real.pi / 3 + 5 * Real.pi / 6 = 7 * Real.pi / 6 + Real.pi by ring, Real.cos_add_pi]
              · simp only [unitVector, Prod.snd_neg]; rw [show 4 * Real.pi / 3 + 5 * Real.pi / 6 = 7 * Real.pi / 6 + Real.pi by ring, Real.sin_add_pi]
            rw [hneg, smul_neg, ← startPoint_two_sub_zero]; simp
          have hneg2 : unitVector (7 * Real.pi / 6) = -unitVector (4 * Real.pi / 3 + 5 * Real.pi / 6) := by
            apply Prod.ext
            · simp only [unitVector, Prod.fst_neg]; rw [show 4 * Real.pi / 3 + 5 * Real.pi / 6 = 7 * Real.pi / 6 + Real.pi by ring, Real.cos_add_pi]; ring
            · simp only [unitVector, Prod.snd_neg]; rw [show 4 * Real.pi / 3 + 5 * Real.pi / 6 = 7 * Real.pi / 6 + Real.pi by ring, Real.sin_add_pi]; ring
          have hdiff : rayPoint n (2, ja) t - startPoint 2 = (startPoint 0 - startPoint 2) + u • unitVector (7 * Real.pi / 6) := by
            rw [hQeq]; apply Prod.ext <;> simp <;> ring
          rw [rayPoint, add_sub_cancel_left] at hdiff
          rw [hdiff, h02, hneg2]
          apply Prod.ext <;> simp <;> ring
        rw [direction, smul_unitVector_eq_iff ht (by linarith), unitVector_eq_iff] at hsub
        rcases hsub.2 with ⟨k, hk⟩
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
        have hm : 5 * (n : ℝ) = 12 * (ja.val : ℝ) + 12 * (n : ℝ) * (k : ℝ) := by
          have h1 := congrArg (· * (12 * (n : ℝ))) hk
          have hv : ((2 : Fin 3).val : ℝ) = 2 := by norm_num
          rw [hv] at h1
          field_simp [hnR] at h1
          linarith
        have hZ : (5 * n : ℤ) = 12 * (ja.val : ℤ) + 12 * (n : ℤ) * k := by exact_mod_cast hm
        have hlt := ja.isLt
        have hk0 : k = 0 := by nlinarith
        subst hk0; simp at hZ
        exact h5 (by omega)
    have hQ1 : rayPoint n (i + 1, j1) (crossingParameter n (i + 1, j1) (i, j0)) = ptOf n (i, j0, j1) :=
      (rayPoint_crossing_eq hci.1).symm
    intro hms
    simp only [VsideSet, Finset.mem_union] at hms
    rcases hms with (h02 | h10) | h21
    · fin_cases i
      · exact hnot02_of 0 j0 _ hci.2.1 hcr.1 hcr.2.1 (Or.inl rfl) h02
      · exact hnot02_of 2 j1 _ hci.2.2 hcr.2.2.1 hcr.2.2.2.1 (Or.inr rfl) (hQ1.symm ▸ h02)
      · exact hnot02_of 2 j0 _ hci.2.1 hcr.1 hcr.2.1 (Or.inr rfl) h02
    · rcases Finset.mem_image.mp h10 with ⟨Q', hQ', hEq⟩
      have hrot_inv : ∀ (a : Fin 3) (ja : Fin n) (t : ℝ), rayPoint n (a, ja) t = rot Q' →
          rayPoint n (a + 2, ja) t = Q' := by
        intro a ja t h
        have := congrArg (fun p => rot (rot p)) h
        rw [rot_cube, rot_rayPoint, rot_rayPoint] at this
        simpa [rotRay, add_assoc] using this
      fin_cases i
      · exact hnot02_of 2 j0 _ hci.2.1 hcr.1 hcr.2.1 (Or.inr rfl) (hrot_inv 0 j0 _ hEq.symm ▸ hQ')
      · exact hnot02_of 0 j0 _ hci.2.1 hcr.1 hcr.2.1 (Or.inl rfl) (hrot_inv 1 j0 _ hEq.symm ▸ hQ')
      · exact hnot02_of 2 j1 _ hci.2.2 hcr.2.2.1 hcr.2.2.2.1 (Or.inr rfl) (hrot_inv 0 j1 _ (hQ1.trans hEq.symm) ▸ hQ')
    · rcases Finset.mem_image.mp h21 with ⟨P1, hP1, hEq1⟩
      rcases Finset.mem_image.mp hP1 with ⟨Q', hQ', hEq2⟩
      have hEq : rot (rot Q') = ptOf n (i, j0, j1) := hEq2.symm ▸ hEq1
      have hrot_inv2 : ∀ (a : Fin 3) (ja : Fin n) (t : ℝ), rayPoint n (a, ja) t = rot (rot Q') →
          rayPoint n (a + 1, ja) t = Q' := by
        intro a ja t h
        have := congrArg rot h
        rw [rot_cube, rot_rayPoint] at this
        exact this
      fin_cases i
      · exact hnot02_of 2 j1 _ hci.2.2 hcr.2.2.1 hcr.2.2.2.1 (Or.inr rfl) (hrot_inv2 1 j1 _ (hQ1.trans hEq.symm) ▸ hQ')
      · exact hnot02_of 2 j0 _ hci.2.1 hcr.1 hcr.2.1 (Or.inr rfl) (hrot_inv2 1 j0 _ hEq.symm ▸ hQ')
      · exact hnot02_of 0 j0 _ hci.2.1 hcr.1 hcr.2.1 (Or.inl rfl) (hrot_inv2 2 j0 _ hEq.symm ▸ hQ')
  exact Finset.mem_sdiff.mpr ⟨hmemFV, by simp [hnotStart, hnotSide]⟩

private lemma ptOfTriple_injOn {n : ℕ} (hn0 : 0 < n) :
    Set.InjOn (ptOfTriple n) (tripleOffSet n : Set (Fin n × Fin n × Fin n)) := by
  intro t1 ht1 t2 ht2 hEq
  rcases t1 with ⟨a0, a1, a2⟩
  rcases t2 with ⟨b0, b1, b2⟩
  have hf1 := (Finset.mem_filter.mp ht1).2
  have hf2 := (Finset.mem_filter.mp ht2).2
  obtain ⟨Q1, ⟨u0, hu0, h10⟩, ⟨u1, hu1, h11⟩, ⟨u2, hu2, h12⟩⟩ :=
    (triple_concurrent_iff hn0 a0 a1 a2 hf1.1 hf1.2.1 hf1.2.2.1).mpr hf1.2.2.2
  obtain ⟨Q2, ⟨v0, hv0, h20⟩, ⟨v1, hv1, h21⟩, ⟨v2, hv2, h22⟩⟩ :=
    (triple_concurrent_iff hn0 b0 b1 b2 hf2.1 hf2.2.1 hf2.2.2.1).mpr hf2.2.2.2
  have hc1 := (offsideCross_iff_crossing hn0 a0 a1 hf1.1.1 hf1.1.2.1 hf1.1.2.2.1 hf1.1.2.2.2.1).mp hf1.1
  have hc2 := (offsideCross_iff_crossing hn0 b0 b1 hf2.1.1 hf2.1.2.1 hf2.1.2.2.1 hf2.1.2.2.2.1).mp hf2.1
  have hQ1eq : Q1 = ptOfTriple n (a0, a1, a2) := by
    have hu := ((rayPoint_eq_iff_unique hc1.1 u0 u1).mp (h10.trans h11.symm)).1
    rw [← h10, hu]; rfl
  have hQ2eq : Q2 = ptOfTriple n (b0, b1, b2) := by
    have hv := ((rayPoint_eq_iff_unique hc2.1 v0 v1).mp (h20.trans h21.symm)).1
    rw [← h20, hv]; rfl
  have hQeq : Q1 = Q2 := hQ1eq.trans (hEq.trans hQ2eq.symm)
  have ha0b0 := (rayPoint_same_vertex_inj hn0 0 hu0 hv0 (h10.trans (hQeq.trans h20.symm))).1
  have ha1b1 := (rayPoint_same_vertex_inj hn0 1 hu1 hv1 (h11.trans (hQeq.trans h21.symm))).1
  have ha2b2 := (rayPoint_same_vertex_inj hn0 2 hu2 hv2 (h12.trans (hQeq.trans h22.symm))).1
  subst ha0b0 ha1b1 ha2b2; rfl

private lemma no_side_ray_of_mem_VoffSet {n : ℕ} (hn0 : 0 < n) {Q : Point} (hQ : Q ∈ VoffSet n)
    (r : Ray n) (t : ℝ) (hstop : onStoppedRay n r t) (hreq : rayPoint n r t = Q) :
    0 < t ∧ 12 * r.2.val ≠ 5 * n ∧ 12 * r.2.val ≠ 7 * n := by
  rcases r with ⟨a, jr⟩
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hQFV : Q ∈ finiteVertices n := (Finset.mem_sdiff.mp hQ).1
  have hQns : Q ∉ VstartSet := fun h => (Finset.mem_sdiff.mp hQ).2 (Finset.mem_union_left _ h)
  have hQnside : Q ∉ VsideSet n := fun h => (Finset.mem_sdiff.mp hQ).2 (Finset.mem_union_right _ h)
  have ht0 : 0 < t := by
    rcases eq_or_lt_of_le hstop.1 with rfl | hlt
    · exfalso; apply hQns; rw [← hreq]; simp [rayPoint, VstartSet]
    · exact hlt
  refine ⟨ht0, ?_, ?_⟩
  · intro h5
    dsimp at h5
    have htle : t ≤ Real.sqrt 3 := ((onStoppedRay_iff hn0 (a, jr) t).mp hstop).2 (Or.inl h5)
    have htlt : t < Real.sqrt 3 := by
      rcases eq_or_lt_of_le htle with rfl | hlt
      · exfalso; apply hQns
        have hhit := (rayPoint_eq_startPoint_iff hn0 (a, jr) (a + 1) hsq3 (by dsimp; fin_cases a <;> decide)).mpr ⟨Or.inl ⟨rfl, h5⟩, rfl⟩
        rw [← hreq, hhit]; exact Finset.mem_image.mpr ⟨a + 1, Finset.mem_univ _, rfl⟩
      · exact hlt
    rcases Finset.mem_union.mp hQFV with hst | hcrimg
    · exact absurd hst hQns
    · rcases Finset.mem_image.mp hcrimg with ⟨⟨r1, r2⟩, hcr12, hQcr⟩
      have hisc := (Finset.mem_filter.mp hcr12).2
      have h12 : 12 ∣ n := ⟨jr.val / 5, by omega⟩
      let j7 : Fin n := ⟨7 * (n / 12), by omega⟩
      have h07 : 12 * j7.val = 7 * n := by dsimp [j7]; omega
      have hrev : rayPoint n (a + 1, j7) (Real.sqrt 3 - t) = Q := by
        rw [← hreq]
        have hbase : ∀ (k : Fin 3), rayPoint n (k + 1, j7) (Real.sqrt 3 - t) = rayPoint n (k, jr) t := by
          intro k
          have hbase0 : rayPoint n (1, j7) (Real.sqrt 3 - t) = rayPoint n (0, jr) t := by
            have hd5 : direction n (0, jr) = unitVector (5 * Real.pi / 6) := by
              simp only [direction, Fin.val_zero, Nat.cast_zero, zero_div, zero_add]
              congr 1
              have h5R : 12 * (jr.val : ℝ) = 5 * (n : ℝ) := by exact_mod_cast h5
              have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
              field_simp [hnR]; linarith
            have hd7 : direction n (1, j7) = -unitVector (5 * Real.pi / 6) := by
              have h7R : 12 * (j7.val : ℝ) = 7 * (n : ℝ) := by exact_mod_cast h07
              have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
              simp only [direction, Fin.val_one, Nat.cast_one]
              have hang : 2 * Real.pi * (1 / 3 + (j7.val : ℝ) / (n : ℝ)) = 5 * Real.pi / 6 + Real.pi := by
                field_simp [hnR]; linarith
              rw [hang]
              apply Prod.ext <;> simp [unitVector, Real.cos_add_pi, Real.sin_add_pi]
            rw [rayPoint, rayPoint, hd5, hd7, show startPoint 1 = startPoint 0 + (startPoint 1 - startPoint 0) by simp,
              startPoint_one_sub_zero]
            apply Prod.ext <;> simp <;> ring
          fin_cases k
          · exact hbase0
          · have := congrArg rot hbase0
            rw [rot_rayPoint, rot_rayPoint] at this; exact this
          · have := congrArg (fun p => rot (rot p)) hbase0
            rw [rot_rayPoint, rot_rayPoint, rot_rayPoint, rot_rayPoint] at this; exact this
        exact hbase a
      have hnoncol : determinant n (a + 1, j7) r1 ≠ 0 ∨ determinant n (a + 1, j7) r2 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have hsq : (direction n (a + 1, j7)).1 ^ 2 + (direction n (a + 1, j7)).2 ^ 2 = 1 := by
          rw [direction]; exact unitVector_sq_sum _
        have h1 : (direction n (a + 1, j7)).1 * (direction n r1).2 - (direction n (a + 1, j7)).2 * (direction n r1).1 = 0 := hboth.1
        have h2 : (direction n (a + 1, j7)).1 * (direction n r2).2 - (direction n (a + 1, j7)).2 * (direction n r2).1 = 0 := hboth.2
        apply hisc.1
        change (direction n r1).1 * (direction n r2).2 - (direction n r1).2 * (direction n r2).1 = 0
        linear_combination
          -((direction n r1).1 * (direction n r2).2 - (direction n r1).2 * (direction n r2).1) * hsq
          + ((direction n (a + 1, j7)).1 * (direction n r1).1 + (direction n (a + 1, j7)).2 * (direction n r1).2) * h2
          - ((direction n (a + 1, j7)).1 * (direction n r2).1 + (direction n (a + 1, j7)).2 * (direction n r2).2) * h1
      have hmem_of_ray : ∀ (s : Ray n) (ts : ℝ), onStoppedRay n s ts → rayPoint n s ts = Q →
          determinant n (a + 1, j7) s ≠ 0 → Q ∈ VsideSet n := by
        intro s ts hstop_s hseq hdet_s
        rcases s with ⟨b, js⟩
        have hts0 : 0 < ts := by
          rcases eq_or_lt_of_le hstop_s.1 with rfl | hlt
          · exfalso; apply hQns; rw [← hseq]; simp [rayPoint, VstartSet]
          · exact hlt
        have huniq := (rayPoint_eq_iff_unique hdet_s (Real.sqrt 3 - t) ts).mp (hrev.trans hseq.symm)
        have hs1 : b = a + 2 := by
          by_cases hA : b = a + 1
          · exfalso
            have : crossingParameter n (a + 1, j7) (b, js) = 0 := by rw [crossingParameter, hA]; simp [cross]
            linarith [huniq.1]
          · by_cases hB : b = a
            · exfalso
              have hdet_r : determinant n (a, jr) (b, js) ≠ 0 := by
                intro h0
                have hneg : direction n (a, jr) = -direction n (a + 1, j7) := by
                  have hsub : rayPoint n (a, jr) t - rayPoint n (a, jr) 0 =
                      (rayPoint n (a + 1, j7) (Real.sqrt 3 - t) - rayPoint n (a + 1, j7) (Real.sqrt 3)) := by
                    rw [hrev, hreq]
                    have hhit := (rayPoint_eq_startPoint_iff hn0 (a + 1, j7) a hsq3 (by dsimp; fin_cases a <;> decide)).mpr
                      ⟨Or.inr ⟨by dsimp; fin_cases a <;> decide, h07⟩, rfl⟩
                    rw [hhit]; simp [rayPoint]
                  simp only [rayPoint] at hsub
                  have h1 : t • direction n (a, jr) = (-t) • direction n (a + 1, j7) := by
                    apply Prod.ext
                    · have := congrArg Prod.fst hsub; dsimp at this ⊢; linarith
                    · have := congrArg Prod.snd hsub; dsimp at this ⊢; linarith
                  apply Prod.ext
                  · have := congrArg Prod.fst h1; dsimp at this ⊢; nlinarith
                  · have := congrArg Prod.snd h1; dsimp at this ⊢; nlinarith
                apply hdet_s
                have : determinant n (a, jr) (b, js) = -determinant n (a + 1, j7) (b, js) := by
                  rw [determinant, determinant, hneg]; simp [cross]; ring
                linarith
              have : crossingParameter n (a, jr) (b, js) = 0 := by rw [crossingParameter, hB]; simp [cross]
              have hu2 := ((rayPoint_eq_iff_unique hdet_r t ts).mp (hreq.trans hseq.symm)).1
              linarith
            · fin_cases a <;> fin_cases b <;> simp_all
        subst hs1
        have hrot_side : ∀ (k : Fin 3),
            rayPoint n (k, j7) (Real.sqrt 3 - t) = Q →
            determinant n (k, j7) (k + 1, js) ≠ 0 →
            Real.sqrt 3 - t = crossingParameter n (k, j7) (k + 1, js) →
            ts = crossingParameter n (k + 1, js) (k, j7) →
            Q ∈ VsideSet n := by
          intro k hQ0 hd h1 h2
          have hbase : ∀ (P : Point),
              rayPoint n (0, j7) (Real.sqrt 3 - t) = P →
              determinant n (0, j7) (1, js) ≠ 0 →
              Real.sqrt 3 - t = crossingParameter n (0, j7) (1, js) →
              ts = crossingParameter n (1, js) (0, j7) →
              P ∈ side02Set n := by
            intro P hP0 hd0 h10 h20
            have h57 := (rayPoint_zero_hits_open_side_iff hn0 j7 js h07).mp
              ⟨hd0, by linarith, by linarith, by linarith⟩
            simp only [side02Set, dif_pos h12, dif_pos hn0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨js, h57, by rw [← h10, hP0]⟩
          fin_cases k
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hbase Q hQ0 hd h1 h2))
          · have hP : rot (rot Q) ∈ side02Set n := by
              apply hbase (rot (rot Q))
              · rw [← hQ0, rot_rayPoint, rot_rayPoint]; rfl
              · dsimp at hd
                change determinant n (rotRay (0, j7)) (rotRay (1, js)) ≠ 0 at hd
                rwa [determinant_rot] at hd
              · dsimp at h1
                change Real.sqrt 3 - t = crossingParameter n (rotRay (0, j7)) (rotRay (1, js)) at h1
                rwa [crossingParameter_rot] at h1
              · dsimp at h2
                change ts = crossingParameter n (rotRay (1, js)) (rotRay (0, j7)) at h2
                rwa [crossingParameter_rot] at h2
            have hQ10 : Q ∈ side10Set n := Finset.mem_image.mpr ⟨rot (rot Q), hP, rot_cube Q⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _ hQ10)
          · have hP : rot Q ∈ side02Set n := by
              apply hbase (rot Q)
              · rw [← hQ0, rot_rayPoint]; rfl
              · dsimp at hd
                change determinant n (rotRay (rotRay (0, j7))) (rotRay (rotRay (1, js))) ≠ 0 at hd
                rwa [determinant_rot, determinant_rot] at hd
              · dsimp at h1
                change Real.sqrt 3 - t = crossingParameter n (rotRay (rotRay (0, j7))) (rotRay (rotRay (1, js))) at h1
                rwa [crossingParameter_rot, crossingParameter_rot] at h1
              · dsimp at h2
                change ts = crossingParameter n (rotRay (rotRay (1, js))) (rotRay (rotRay (0, j7))) at h2
                rwa [crossingParameter_rot, crossingParameter_rot] at h2
            have hQ21 : Q ∈ side21Set n :=
              Finset.mem_image.mpr ⟨rot (rot Q), Finset.mem_image.mpr ⟨rot Q, hP, rfl⟩, rot_cube Q⟩
            exact Finset.mem_union_right _ hQ21
        have ha2 : a + 2 = (a + 1) + 1 := by fin_cases a <;> decide
        rw [ha2] at hdet_s huniq
        exact hrot_side (a + 1) hrev hdet_s huniq.1 huniq.2
      rcases hnoncol with hnc1 | hnc2
      · exact hQnside (hmem_of_ray r1 _ hisc.2.1 hQcr hnc1)
      · exact hQnside (hmem_of_ray r2 _ hisc.2.2 ((rayPoint_crossing_eq hisc.1).symm.trans hQcr) hnc2)
  · intro h7
    dsimp at h7
    have htle : t ≤ Real.sqrt 3 := ((onStoppedRay_iff hn0 (a, jr) t).mp hstop).2 (Or.inr h7)
    have htlt : t < Real.sqrt 3 := by
      rcases eq_or_lt_of_le htle with rfl | hlt
      · exfalso; apply hQns
        have hhit := (rayPoint_eq_startPoint_iff hn0 (a, jr) (a + 2) hsq3 (by dsimp; fin_cases a <;> decide)).mpr ⟨Or.inr ⟨rfl, h7⟩, rfl⟩
        rw [← hreq, hhit]; exact Finset.mem_image.mpr ⟨a + 2, Finset.mem_univ _, rfl⟩
      · exact hlt
    rcases Finset.mem_union.mp hQFV with hst | hcrimg
    · exact absurd hst hQns
    · rcases Finset.mem_image.mp hcrimg with ⟨⟨r1, r2⟩, hcr12, hQcr⟩
      have hisc := (Finset.mem_filter.mp hcr12).2
      have h12 : 12 ∣ n := ⟨jr.val / 7, by omega⟩
      have hnoncol : determinant n (a, jr) r1 ≠ 0 ∨ determinant n (a, jr) r2 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have hsq : (direction n (a, jr)).1 ^ 2 + (direction n (a, jr)).2 ^ 2 = 1 := by
          rw [direction]; exact unitVector_sq_sum _
        have h1 : (direction n (a, jr)).1 * (direction n r1).2 - (direction n (a, jr)).2 * (direction n r1).1 = 0 := hboth.1
        have h2 : (direction n (a, jr)).1 * (direction n r2).2 - (direction n (a, jr)).2 * (direction n r2).1 = 0 := hboth.2
        apply hisc.1
        change (direction n r1).1 * (direction n r2).2 - (direction n r1).2 * (direction n r2).1 = 0
        linear_combination
          -((direction n r1).1 * (direction n r2).2 - (direction n r1).2 * (direction n r2).1) * hsq
          + ((direction n (a, jr)).1 * (direction n r1).1 + (direction n (a, jr)).2 * (direction n r1).2) * h2
          - ((direction n (a, jr)).1 * (direction n r2).1 + (direction n (a, jr)).2 * (direction n r2).2) * h1
      have hmem_of_ray : ∀ (s : Ray n) (ts : ℝ), onStoppedRay n s ts → rayPoint n s ts = Q →
          determinant n (a, jr) s ≠ 0 → Q ∈ VsideSet n := by
        intro s ts hstop_s hseq hdet_s
        rcases s with ⟨b, js⟩
        have hts0 : 0 < ts := by
          rcases eq_or_lt_of_le hstop_s.1 with rfl | hlt
          · exfalso; apply hQns; rw [← hseq]; simp [rayPoint, VstartSet]
          · exact hlt
        have huniq := (rayPoint_eq_iff_unique hdet_s t ts).mp (hreq.trans hseq.symm)
        have hs1 : b = a + 1 := by
          by_cases hA : b = a
          · exfalso
            have : crossingParameter n (a, jr) (b, js) = 0 := by rw [crossingParameter, hA]; simp [cross]
            linarith [huniq.1]
          · by_cases hB : b = a + 2
            · exfalso
              subst hB
              have hsp : startPoint (a + 2) - startPoint a = Real.sqrt 3 • direction n (a, jr) := by
                have hhit := (rayPoint_eq_startPoint_iff hn0 (a, jr) (a + 2) hsq3 (by dsimp; fin_cases a <;> decide)).mpr ⟨Or.inr ⟨rfl, h7⟩, rfl⟩
                rw [← hhit, rayPoint, add_sub_cancel_left]
              have hcp3 : crossingParameter n (a, jr) (a + 2, js) = Real.sqrt 3 := by
                rw [crossingParameter, hsp, cross_smul_left]
                exact mul_div_cancel_right₀ _ hdet_s
              linarith [huniq.1]
            · fin_cases a <;> fin_cases b <;> simp_all
        subst hs1
        let j7 : Fin n := ⟨7 * (n / 12), by omega⟩
        have h07 : 12 * j7.val = 7 * n := by dsimp [j7]; omega
        have hjreq : jr = j7 := Fin.ext (by dsimp [j7]; omega)
        rw [hjreq] at hreq hdet_s huniq
        have hbase : ∀ (P : Point),
            rayPoint n (0, j7) t = P →
            determinant n (0, j7) (1, js) ≠ 0 →
            t = crossingParameter n (0, j7) (1, js) →
            ts = crossingParameter n (1, js) (0, j7) →
            P ∈ side02Set n := by
          intro P hP0 hd0 h10 h20
          have h57 := (rayPoint_zero_hits_open_side_iff hn0 j7 js h07).mp
            ⟨hd0, by linarith, by linarith, by linarith⟩
          simp only [side02Set, dif_pos h12, dif_pos hn0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨js, h57, by rw [← h10, hP0]⟩
        fin_cases a
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hbase Q hreq hdet_s huniq.1 huniq.2))
        · have hP : rot (rot Q) ∈ side02Set n := by
            apply hbase (rot (rot Q))
            · rw [← hreq, rot_rayPoint, rot_rayPoint]; rfl
            · dsimp at hdet_s
              change determinant n (rotRay (0, j7)) (rotRay (1, js)) ≠ 0 at hdet_s
              rwa [determinant_rot] at hdet_s
            · dsimp at huniq
              have hu1 : t = crossingParameter n (rotRay (0, j7)) (rotRay (1, js)) := huniq.1
              rwa [crossingParameter_rot] at hu1
            · dsimp at huniq
              have hu2 : ts = crossingParameter n (rotRay (1, js)) (rotRay (0, j7)) := huniq.2
              rwa [crossingParameter_rot] at hu2
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨rot (rot Q), hP, rot_cube Q⟩))
        · have hP : rot Q ∈ side02Set n := by
            apply hbase (rot Q)
            · rw [← hreq, rot_rayPoint]; rfl
            · dsimp at hdet_s
              change determinant n (rotRay (rotRay (0, j7))) (rotRay (rotRay (1, js))) ≠ 0 at hdet_s
              rwa [determinant_rot, determinant_rot] at hdet_s
            · dsimp at huniq
              have hu1 : t = crossingParameter n (rotRay (rotRay (0, j7))) (rotRay (rotRay (1, js))) := huniq.1
              rwa [crossingParameter_rot, crossingParameter_rot] at hu1
            · dsimp at huniq
              have hu2 : ts = crossingParameter n (rotRay (rotRay (1, js))) (rotRay (rotRay (0, j7))) := huniq.2
              rwa [crossingParameter_rot, crossingParameter_rot] at hu2
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨rot (rot Q), Finset.mem_image.mpr ⟨rot Q, hP, rfl⟩, rot_cube Q⟩)
      rcases hnoncol with hnc1 | hnc2
      · exact hQnside (hmem_of_ray r1 _ hisc.2.1 hQcr hnc1)
      · exact hQnside (hmem_of_ray r2 _ hisc.2.2 ((rayPoint_crossing_eq hisc.1).symm.trans hQcr) hnc2)

private lemma pair_in_fiber_of_rays {n : ℕ} (hn0 : 0 < n) (Q : Point)
    (i : Fin 3) (ja jb : Fin n) (ta tb : ℝ)
    (hta : 0 < ta) (htb : 0 < tb)
    (ha5 : 12 * ja.val ≠ 5 * n) (ha7 : 12 * ja.val ≠ 7 * n)
    (hb5 : 12 * jb.val ≠ 5 * n) (hb7 : 12 * jb.val ≠ 7 * n)
    (hQa : rayPoint n (i, ja) ta = Q) (hQb : rayPoint n (i + 1, jb) tb = Q) :
    (i, ja, jb) ∈ (P3Set n).filter (fun x => ptOf n x = Q) := by
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hdet : determinant n (i, ja) (i + 1, jb) ≠ 0 := by
    intro h0
    have hcol : cross (startPoint (i + 1) - startPoint i) (direction n (i, ja)) = 0 := by
      have hsub : startPoint (i + 1) - startPoint i = ta • direction n (i, ja) - tb • direction n (i + 1, jb) := by
        have := hQa.trans hQb.symm
        simp only [rayPoint] at this
        apply Prod.ext
        · have := congrArg Prod.fst this; dsimp at this ⊢; linarith
        · have := congrArg Prod.snd this; dsimp at this ⊢; linarith
      rw [hsub, cross_sub_left, cross_smul_left, cross_smul_left, cross_self, mul_zero, zero_sub]
      have hba : cross (direction n (i + 1, jb)) (direction n (i, ja)) = -determinant n (i, ja) (i + 1, jb) :=
        cross_antisymm _ _
      rw [hba, h0]; ring
    have hcol0 : cross (startPoint 1 - startPoint 0) (direction n (0, ja)) = 0 := by
      fin_cases i
      · exact hcol
      · rw [← cross_rot, ← cross_rot, rot_sub, rot_sub, rot_startPoint, rot_startPoint,
          rot_startPoint, rot_startPoint, rot_direction, rot_direction] at hcol
        exact hcol
      · rw [← cross_rot, rot_sub, rot_startPoint, rot_startPoint, rot_direction] at hcol
        exact hcol
    have h11 : 12 * ja.val = 11 * n := by
      rw [startPoint_one_sub_zero, cross_smul_left, direction, cross_unitVector] at hcol0
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
      have hsin0 : Real.sin (2 * Real.pi * ((12 * (ja.val : ℤ) - 5 * (n : ℤ) : ℤ) : ℝ) / (2 * ((6 * n : ℕ) : ℝ))) = 0 := by
        have h1 := (mul_eq_zero.mp hcol0).resolve_left hsq3.ne'
        convert h1 using 2; simp only [Fin.val_zero, Nat.cast_zero, zero_div, zero_add]; push_cast; field_simp [hnR]; ring
      have hm : 0 < 6 * n := by omega
      have h2m : (2 * ((6 * n : ℕ) : ℤ)) = 12 * (n : ℤ) := by push_cast; ring
      have hmod := (sin_two_pi_div_sign hm (12 * (ja.val : ℤ) - 5 * (n : ℤ))).2.2.mp hsin0
      rw [h2m] at hmod
      have hlt := ja.isLt
      have h5or11 : 12 * ja.val = 5 * n ∨ 12 * ja.val = 11 * n := by
        by_cases hge : 5 * (n : ℤ) ≤ 12 * (ja.val : ℤ)
        · have he : (12 * (ja.val : ℤ) - 5 * (n : ℤ)) % (12 * (n : ℤ)) = 12 * (ja.val : ℤ) - 5 * (n : ℤ) :=
            Int.emod_eq_of_lt (by omega) (by omega)
          omega
        · have he : (12 * (ja.val : ℤ) - 5 * (n : ℤ)) % (12 * (n : ℤ)) = 12 * (ja.val : ℤ) + 7 * (n : ℤ) := by
            have : 12 * (ja.val : ℤ) - 5 * (n : ℤ) = (12 * (ja.val : ℤ) + 7 * (n : ℤ)) + (-1) * (12 * (n : ℤ)) := by ring
            rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
          omega
      exact h5or11.resolve_left ha5
    have hcol_b : cross (startPoint (i + 1) - startPoint i) (direction n (i + 1, jb)) = 0 := by
      have hsub : startPoint (i + 1) - startPoint i = ta • direction n (i, ja) - tb • direction n (i + 1, jb) := by
        have := hQa.trans hQb.symm
        simp only [rayPoint] at this
        apply Prod.ext
        · have := congrArg Prod.fst this; dsimp at this ⊢; linarith
        · have := congrArg Prod.snd this; dsimp at this ⊢; linarith
      rw [hsub, cross_sub_left, cross_smul_left, cross_smul_left, cross_self, mul_zero, sub_zero]
      change ta * determinant n (i, ja) (i + 1, jb) = 0
      rw [h0, mul_zero]
    have hcol_b0 : cross (startPoint 1 - startPoint 0) (direction n (1, jb)) = 0 := by
      fin_cases i
      · exact hcol_b
      · rw [← cross_rot, ← cross_rot, rot_sub, rot_sub, rot_startPoint, rot_startPoint,
          rot_startPoint, rot_startPoint, rot_direction, rot_direction] at hcol_b
        exact hcol_b
      · rw [← cross_rot, rot_sub, rot_startPoint, rot_startPoint, rot_direction] at hcol_b
        exact hcol_b
    have h1b : 12 * jb.val = n := by
      rw [num0_01] at hcol_b0
      have hsin0 := (mul_eq_zero.mp hcol_b0).resolve_left hsq3.ne'
      have hm : 0 < 6 * n := by omega
      have h2m : (2 * ((6 * n : ℕ) : ℤ)) = 12 * (n : ℤ) := by push_cast; ring
      have hmod := (sin_two_pi_div_sign hm (12 * (jb.val : ℤ) - (n : ℤ))).2.2.mp hsin0
      rw [h2m] at hmod
      have hlt := jb.isLt
      have h1or7 : 12 * jb.val = n ∨ 12 * jb.val = 7 * n := by
        by_cases hge : (n : ℤ) ≤ 12 * (jb.val : ℤ)
        · have he : (12 * (jb.val : ℤ) - (n : ℤ)) % (12 * (n : ℤ)) = 12 * (jb.val : ℤ) - (n : ℤ) :=
            Int.emod_eq_of_lt (by omega) (by omega)
          omega
        · have he : (12 * (jb.val : ℤ) - (n : ℤ)) % (12 * (n : ℤ)) = 12 * (jb.val : ℤ) + 11 * (n : ℤ) := by
            have : 12 * (jb.val : ℤ) - (n : ℤ) = (12 * (jb.val : ℤ) + 11 * (n : ℤ)) + (-1) * (12 * (n : ℤ)) := by ring
            rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
          omega
      exact h1or7.resolve_right hb7
    have hopp : rayPoint n (0, ja) ta = rayPoint n (1, jb) tb → False := by
      intro heq0
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
      have h11R : 12 * (ja.val : ℝ) = 11 * (n : ℝ) := by exact_mod_cast h11
      have h1R : 12 * (jb.val : ℝ) = (n : ℝ) := by exact_mod_cast h1b
      have hda : direction n (0, ja) = -unitVector (5 * Real.pi / 6) := by
        simp only [direction, Fin.val_zero, Nat.cast_zero, zero_div, zero_add]
        have : 2 * Real.pi * ((ja.val : ℝ) / (n : ℝ)) = 5 * Real.pi / 6 + Real.pi := by field_simp [hnR]; linarith
        rw [this]; apply Prod.ext <;> simp [unitVector, Real.cos_add_pi, Real.sin_add_pi]
      have hdb : direction n (1, jb) = unitVector (5 * Real.pi / 6) := by
        simp only [direction, Fin.val_one, Nat.cast_one]
        congr 1; field_simp [hnR]; linarith
      have hsum : (Real.sqrt 3 + ta + tb) • unitVector (5 * Real.pi / 6) = (0 : Point) := by
        have h1 : startPoint 1 - startPoint 0 + tb • direction n (1, jb) - ta • direction n (0, ja) = (0 : Point) := by
          simp only [rayPoint] at heq0
          apply Prod.ext
          · have := congrArg Prod.fst heq0; dsimp at this ⊢; linarith
          · have := congrArg Prod.snd heq0; dsimp at this ⊢; linarith
        rw [startPoint_one_sub_zero, hda, hdb] at h1
        convert h1 using 1; apply Prod.ext <;> simp <;> ring
      have hsq := unitVector_sq_sum (5 * Real.pi / 6)
      have hf := congrArg Prod.fst hsum; have hs := congrArg Prod.snd hsum; dsimp at hf hs
      have hpos : 0 < Real.sqrt 3 + ta + tb := by linarith
      have h1 := (mul_eq_zero.mp hf).resolve_left hpos.ne'
      have h2 := (mul_eq_zero.mp hs).resolve_left hpos.ne'
      nlinarith
    apply hopp
    fin_cases i
    · exact hQa.trans hQb.symm
    · have := congrArg (fun p => rot (rot p)) (hQa.trans hQb.symm)
      rw [rot_rayPoint, rot_rayPoint, rot_rayPoint, rot_rayPoint] at this; exact this
    · have := congrArg rot (hQa.trans hQb.symm)
      rw [rot_rayPoint, rot_rayPoint] at this; exact this
  have huniq := (rayPoint_eq_iff_unique hdet ta tb).mp (hQa.trans hQb.symm)
  have hci : determinant n (0, ja) (1, jb) ≠ 0 ∧
      0 < crossingParameter n (0, ja) (1, jb) ∧
      0 < crossingParameter n (1, jb) (0, ja) := by
    have h1 : determinant n (i, ja) (i + 1, jb) ≠ 0 ∧
        0 < crossingParameter n (i, ja) (i + 1, jb) ∧
        0 < crossingParameter n (i + 1, jb) (i, ja) := ⟨hdet, huniq.1 ▸ hta, huniq.2 ▸ htb⟩
    fin_cases i
    · exact h1
    · dsimp at h1
      change determinant n (rotRay (0, ja)) (rotRay (1, jb)) ≠ 0 ∧
        0 < crossingParameter n (rotRay (0, ja)) (rotRay (1, jb)) ∧
        0 < crossingParameter n (rotRay (1, jb)) (rotRay (0, ja)) at h1
      rwa [determinant_rot, crossingParameter_rot, crossingParameter_rot] at h1
    · dsimp at h1
      change determinant n (rotRay (rotRay (0, ja))) (rotRay (rotRay (1, jb))) ≠ 0 ∧
        0 < crossingParameter n (rotRay (rotRay (0, ja))) (rotRay (rotRay (1, jb))) ∧
        0 < crossingParameter n (rotRay (rotRay (1, jb))) (rotRay (rotRay (0, ja))) at h1
      rwa [determinant_rot, determinant_rot, crossingParameter_rot, crossingParameter_rot,
        crossingParameter_rot, crossingParameter_rot] at h1
  have hcr : offsideCross n ja.val jb.val :=
    (offsideCross_iff_crossing hn0 ja jb ha5 ha7 hb5 hb7).mpr hci
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr⟩⟩, ?_⟩
  change rayPoint n (i, ja) (crossingParameter n (i, ja) (i + 1, jb)) = Q
  rw [← huniq.1]; exact hQa

/-- Main geometry theorem: exact inclusion-exclusion count of `finiteVertices n`. -/
theorem finiteVertices_card_decomp {n : ℕ} (hn : 3 ≤ n) :
    (finiteVertices n).card + 2 * (tripleOffSet n).card =
    3 + 3 * (p01OffSet n).card + if 12 ∣ n then 3 * (n / 6 - 1) else 0 := by
  classical
  have hn0 : 0 < n := by omega
  have hVstart_card : VstartSet.card = 3 := by
    rw [VstartSet, Finset.card_image_of_injective _ startPoint_injective, Finset.card_fin]
  have hVstart_sub : VstartSet ⊆ finiteVertices n := Finset.subset_union_left
  obtain ⟨hVside_card, hdisj_start_side, hVside_sub⟩ := VsideSet_props hn0
  have hFV_card : (finiteVertices n).card = VstartSet.card + (VsideSet n).card + (VoffSet n).card := by
    have hsub : VstartSet ∪ VsideSet n ⊆ finiteVertices n := Finset.union_subset hVstart_sub hVside_sub
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_union_of_disjoint hdisj_start_side] at h1
    change (VoffSet n).card + _ = _ at h1
    omega
  have hP3_card : (P3Set n).card = 3 * (p01OffSet n).card := by
    rw [P3Set, Finset.card_product, Finset.card_fin]
  have hptOf_mem := ptOf_mem_VoffSet hn0
  have hV3_card : (V3Set n).card = (tripleOffSet n).card :=
    Finset.card_image_of_injOn (ptOfTriple_injOn hn0)
  have hV3_sub : V3Set n ⊆ VoffSet n := by
    intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨⟨j0, j1, j2⟩, ht, rfl⟩
    have hf := (Finset.mem_filter.mp ht).2
    exact hptOf_mem (0, j0, j1) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.1⟩⟩)
  have hfiber : ∀ Q ∈ VoffSet n, ((P3Set n).filter (fun x => ptOf n x = Q)).card = if Q ∈ V3Set n then 3 else 1 := by
    intro Q hQ
    have hQFV : Q ∈ finiteVertices n := (Finset.mem_sdiff.mp hQ).1
    have hQns : Q ∉ VstartSet := fun h => (Finset.mem_sdiff.mp hQ).2 (Finset.mem_union_left _ h)
    have hfiber_spec : ∀ x ∈ (P3Set n).filter (fun x => ptOf n x = Q),
        ∃ ta tb : ℝ, 0 < ta ∧ 0 < tb ∧
        12 * x.2.1.val ≠ 5 * n ∧ 12 * x.2.1.val ≠ 7 * n ∧
        12 * x.2.2.val ≠ 5 * n ∧ 12 * x.2.2.val ≠ 7 * n ∧
        rayPoint n (x.1, x.2.1) ta = Q ∧ rayPoint n (x.1 + 1, x.2.2) tb = Q := by
      rintro ⟨i, ja, jb⟩ hx
      have hxP := (Finset.mem_filter.mp hx).1
      have hQeq : ptOf n (i, ja, jb) = Q := (Finset.mem_filter.mp hx).2
      have hcr := (Finset.mem_filter.mp (Finset.mem_product.mp hxP).2).2
      have hc0 := (offsideCross_iff_crossing hn0 ja jb hcr.1 hcr.2.1 hcr.2.2.1 hcr.2.2.2.1).mp hcr
      have hci : determinant n (i, ja) (i + 1, jb) ≠ 0 ∧
          0 < crossingParameter n (i, ja) (i + 1, jb) ∧
          0 < crossingParameter n (i + 1, jb) (i, ja) := by
        fin_cases i
        · exact hc0
        · change determinant n (rotRay (0, ja)) (rotRay (1, jb)) ≠ 0 ∧
            0 < crossingParameter n (rotRay (0, ja)) (rotRay (1, jb)) ∧
            0 < crossingParameter n (rotRay (1, jb)) (rotRay (0, ja))
          rw [determinant_rot, crossingParameter_rot, crossingParameter_rot]; exact hc0
        · change determinant n (rotRay (rotRay (0, ja))) (rotRay (rotRay (1, jb))) ≠ 0 ∧
            0 < crossingParameter n (rotRay (rotRay (0, ja))) (rotRay (rotRay (1, jb))) ∧
            0 < crossingParameter n (rotRay (rotRay (1, jb))) (rotRay (rotRay (0, ja)))
          rw [determinant_rot, determinant_rot, crossingParameter_rot, crossingParameter_rot,
            crossingParameter_rot, crossingParameter_rot]; exact hc0
      exact ⟨_, _, hci.2.1, hci.2.2, hcr.1, hcr.2.1, hcr.2.2.1, hcr.2.2.2.1, hQeq,
        (rayPoint_crossing_eq hci.1).symm.trans hQeq⟩
    have huniq_i : ∀ i : Fin 3, ∀ a b : Fin n × Fin n,
        (i, a) ∈ (P3Set n).filter (fun x => ptOf n x = Q) → (i, b) ∈ (P3Set n).filter (fun x => ptOf n x = Q) → a = b := by
      intro i ⟨a0, a1⟩ ⟨b0, b1⟩ ha hb
      obtain ⟨ta0, ta1, hta0, hta1, _, _, _, _, hQa0, hQa1⟩ := hfiber_spec (i, a0, a1) ha
      obtain ⟨tb0, tb1, htb0, htb1, _, _, _, _, hQb0, hQb1⟩ := hfiber_spec (i, b0, b1) hb
      have h0 := (rayPoint_same_vertex_inj hn0 i hta0 htb0 (hQa0.trans hQb0.symm)).1
      have h1 := (rayPoint_same_vertex_inj hn0 (i + 1) hta1 htb1 (hQa1.trans hQb1.symm)).1
      subst h0 h1; rfl
    split_ifs with hQV3
    · rcases Finset.mem_image.mp hQV3 with ⟨⟨j0, j1, j2⟩, ht, hQeq⟩
      have hf := (Finset.mem_filter.mp ht).2
      obtain ⟨Q', ⟨t0, ht0, h0⟩, ⟨t1, ht1, h1⟩, ⟨t2, ht2, h2⟩⟩ :=
        (triple_concurrent_iff hn0 j0 j1 j2 hf.1 hf.2.1 hf.2.2.1).mpr hf.2.2.2
      have hc01 := (offsideCross_iff_crossing hn0 j0 j1 hf.1.1 hf.1.2.1 hf.1.2.2.1 hf.1.2.2.2.1).mp hf.1
      have hQ'eq : Q' = Q := by
        have hu := ((rayPoint_eq_iff_unique hc01.1 t0 t1).mp (h0.trans h1.symm)).1
        rw [← h0, hu]; exact hQeq
      subst hQ'eq
      have hm0 := pair_in_fiber_of_rays hn0 Q' 0 j0 j1 t0 t1 ht0 ht1 hf.1.1 hf.1.2.1 hf.1.2.2.1 hf.1.2.2.2.1 h0 h1
      have hm1 := pair_in_fiber_of_rays hn0 Q' 1 j1 j2 t1 t2 ht1 ht2 hf.2.1.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2.1 h1 h2
      have hm2 := pair_in_fiber_of_rays hn0 Q' 2 j2 j0 t2 t0 ht2 ht0 hf.2.2.1.1 hf.2.2.1.2.1 hf.2.2.1.2.2.1 hf.2.2.1.2.2.2.1 h2 h0
      have hfib_eq : (P3Set n).filter (fun x => ptOf n x = Q') = {(0, j0, j1), (1, j1, j2), (2, j2, j0)} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rcases x with ⟨i, a, b⟩
          intro hx
          fin_cases i
          · left; have := huniq_i 0 (a, b) (j0, j1) hx hm0; exact Prod.ext rfl this
          · right; left; have := huniq_i 1 (a, b) (j1, j2) hx hm1; exact Prod.ext rfl this
          · right; right; have := huniq_i 2 (a, b) (j2, j0) hx hm2; exact Prod.ext rfl this
        · rintro (rfl | rfl | rfl) <;> assumption
      rw [hfib_eq, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    · have hex_fib : ∃ x, x ∈ (P3Set n).filter (fun x => ptOf n x = Q) := by
        rcases Finset.mem_union.mp hQFV with hst | hcrimg
        · exact absurd hst hQns
        · rcases Finset.mem_image.mp hcrimg with ⟨⟨r1, r2⟩, hcr12, hQcr⟩
          have hisc := (Finset.mem_filter.mp hcr12).2
          have h1 := no_side_ray_of_mem_VoffSet hn0 hQ r1 _ hisc.2.1 hQcr
          have h2 := no_side_ray_of_mem_VoffSet hn0 hQ r2 _ hisc.2.2 ((rayPoint_crossing_eq hisc.1).symm.trans hQcr)
          have hne : r1.1 ≠ r2.1 := by
            intro heq
            rcases r1 with ⟨a, ja⟩; rcases r2 with ⟨b, jb⟩; dsimp at heq; subst heq
            exact hQns (by rw [← hQcr, isCrossing_same_vertex_eq_startPoint hisc]; exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
          rcases r1 with ⟨a, ja⟩; rcases r2 with ⟨b, jb⟩
          fin_cases a <;> fin_cases b
          · exact absurd rfl hne
          · exact ⟨(0, ja, jb), pair_in_fiber_of_rays hn0 Q 0 ja jb _ _ h1.1 h2.1 h1.2.1 h1.2.2 h2.2.1 h2.2.2 hQcr ((rayPoint_crossing_eq hisc.1).symm.trans hQcr)⟩
          · exact ⟨(2, jb, ja), pair_in_fiber_of_rays hn0 Q 2 jb ja _ _ h2.1 h1.1 h2.2.1 h2.2.2 h1.2.1 h1.2.2 ((rayPoint_crossing_eq hisc.1).symm.trans hQcr) hQcr⟩
          · exact ⟨(0, jb, ja), pair_in_fiber_of_rays hn0 Q 0 jb ja _ _ h2.1 h1.1 h2.2.1 h2.2.2 h1.2.1 h1.2.2 ((rayPoint_crossing_eq hisc.1).symm.trans hQcr) hQcr⟩
          · exact absurd rfl hne
          · exact ⟨(1, ja, jb), pair_in_fiber_of_rays hn0 Q 1 ja jb _ _ h1.1 h2.1 h1.2.1 h1.2.2 h2.2.1 h2.2.2 hQcr ((rayPoint_crossing_eq hisc.1).symm.trans hQcr)⟩
          · exact ⟨(2, ja, jb), pair_in_fiber_of_rays hn0 Q 2 ja jb _ _ h1.1 h2.1 h1.2.1 h1.2.2 h2.2.1 h2.2.2 hQcr ((rayPoint_crossing_eq hisc.1).symm.trans hQcr)⟩
          · exact ⟨(1, jb, ja), pair_in_fiber_of_rays hn0 Q 1 jb ja _ _ h2.1 h1.1 h2.2.1 h2.2.2 h1.2.1 h1.2.2 ((rayPoint_crossing_eq hisc.1).symm.trans hQcr) hQcr⟩
          · exact absurd rfl hne
      obtain ⟨x0, hx0⟩ := hex_fib
      have hfib_eq : (P3Set n).filter (fun x => ptOf n x = Q) = {x0} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hi : x.1 = x0.1
          · rcases x with ⟨i, a, b⟩; rcases x0 with ⟨i0, a0, b0⟩; dsimp at hi; subst hi
            exact Prod.ext rfl (huniq_i i (a, b) (a0, b0) hx hx0)
          · exfalso; apply hQV3
            obtain ⟨tx1, tx2, htx1, htx2, hx15, hx17, hx25, hx27, hQx1, hQx2⟩ := hfiber_spec x hx
            obtain ⟨ty1, ty2, hty1, hty2, hy15, hy17, hy25, hy27, hQy1, hQy2⟩ := hfiber_spec x0 hx0
            have h3v : (∃ j0 : Fin n, ∃ t0 > 0, 12 * j0.val ≠ 5 * n ∧ 12 * j0.val ≠ 7 * n ∧ rayPoint n (0, j0) t0 = Q) ∧
                       (∃ j1 : Fin n, ∃ t1 > 0, 12 * j1.val ≠ 5 * n ∧ 12 * j1.val ≠ 7 * n ∧ rayPoint n (1, j1) t1 = Q) ∧
                       (∃ j2 : Fin n, ∃ t2 > 0, 12 * j2.val ≠ 5 * n ∧ 12 * j2.val ≠ 7 * n ∧ rayPoint n (2, j2) t2 = Q) := by
              rcases x with ⟨ix, xa, xb⟩; rcases x0 with ⟨iy, ya, yb⟩
              dsimp at hi hQx1 hQx2 hQy1 hQy2 hx15 hx17 hx25 hx27 hy15 hy17 hy25 hy27
              fin_cases ix <;> fin_cases iy
              · exact absurd rfl hi
              · exact ⟨⟨xa, tx1, htx1, hx15, hx17, hQx1⟩, ⟨xb, tx2, htx2, hx25, hx27, hQx2⟩, ⟨yb, ty2, hty2, hy25, hy27, hQy2⟩⟩
              · exact ⟨⟨xa, tx1, htx1, hx15, hx17, hQx1⟩, ⟨xb, tx2, htx2, hx25, hx27, hQx2⟩, ⟨ya, ty1, hty1, hy15, hy17, hQy1⟩⟩
              · exact ⟨⟨ya, ty1, hty1, hy15, hy17, hQy1⟩, ⟨xa, tx1, htx1, hx15, hx17, hQx1⟩, ⟨xb, tx2, htx2, hx25, hx27, hQx2⟩⟩
              · exact absurd rfl hi
              · exact ⟨⟨yb, ty2, hty2, hy25, hy27, hQy2⟩, ⟨xa, tx1, htx1, hx15, hx17, hQx1⟩, ⟨xb, tx2, htx2, hx25, hx27, hQx2⟩⟩
              · exact ⟨⟨xb, tx2, htx2, hx25, hx27, hQx2⟩, ⟨yb, ty2, hty2, hy25, hy27, hQy2⟩, ⟨xa, tx1, htx1, hx15, hx17, hQx1⟩⟩
              · exact ⟨⟨xb, tx2, htx2, hx25, hx27, hQx2⟩, ⟨ya, ty1, hty1, hy15, hy17, hQy1⟩, ⟨xa, tx1, htx1, hx15, hx17, hQx1⟩⟩
              · exact absurd rfl hi
            rcases h3v with ⟨⟨j0, t0, ht0, h05, h07, hQ0⟩, ⟨j1, t1, ht1, h15, h17, hQ1⟩, ⟨j2, t2, ht2, h25, h27, hQ2⟩⟩
            have hm0 := pair_in_fiber_of_rays hn0 Q 0 j0 j1 t0 t1 ht0 ht1 h05 h07 h15 h17 hQ0 hQ1
            have hm1 := pair_in_fiber_of_rays hn0 Q 1 j1 j2 t1 t2 ht1 ht2 h15 h17 h25 h27 hQ1 hQ2
            have hm2 := pair_in_fiber_of_rays hn0 Q 2 j2 j0 t2 t0 ht2 ht0 h25 h27 h05 h07 hQ2 hQ0
            have h01 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hm0).1).2).2
            have h12 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hm1).1).2).2
            have h20 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hm2).1).2).2
            have hsin0 := (triple_concurrent_iff hn0 j0 j1 j2 h01 h12 h20).mp ⟨Q, ⟨t0, ht0, hQ0⟩, ⟨t1, ht1, hQ1⟩, ⟨t2, ht2, hQ2⟩⟩
            refine Finset.mem_image.mpr ⟨(j0, j1, j2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01, h12, h20, hsin0⟩, ?_⟩
            exact (Finset.mem_filter.mp hm0).2
        · rintro rfl; exact hx0
      rw [hfib_eq, Finset.card_singleton]
  have hdouble : (P3Set n).card = ∑ Q ∈ VoffSet n, if Q ∈ V3Set n then 3 else 1 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := ptOf n) (t := VoffSet n) hptOf_mem]
    exact Finset.sum_congr rfl hfiber
  have hsum_Voff : (∑ Q ∈ VoffSet n, if Q ∈ V3Set n then 3 else 1) = (VoffSet n).card + 2 * (V3Set n).card := by
    have hrew : ∀ Q ∈ VoffSet n, (if Q ∈ V3Set n then (3 : ℕ) else 1) = 1 + (if Q ∈ V3Set n then 2 else 0) := by
      intro Q _; split_ifs <;> omega
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    have : (VoffSet n).filter (fun Q => Q ∈ V3Set n) = V3Set n := by
      ext Q; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hV3_sub h, h⟩⟩
    rw [this]
  rw [hP3_card, hsum_Voff, hV3_card] at hdouble
  omega

end FinCount

end A338123Geom

namespace A338123P01
open A338123Geom

lemma offsideCross_iff_regions {n j0 j1 : ℕ} (hn : 0 < n) (hj0 : j0 < n) (hj1 : j1 < n) :
    offsideCross n j0 j1 ↔
      (5 * n < 12 * j0 ∧ 12 * j0 < 11 * n ∧ 12 * j0 < 12 * j1 + 4 * n ∧ 12 * j1 < 7 * n ∧
        12 * j0 ≠ 7 * n ∧ 12 * j1 ≠ 5 * n) ∨
      (let w0 := if 12 * j0 < 5 * n then j0 + n else j0
       let w1 := if 12 * j1 < n then j1 + n else j1
       11 * n < 12 * w0 ∧ 12 * w0 < 17 * n ∧ 7 * n < 12 * w1 ∧ 12 * w1 + 4 * n < 12 * w0) := by
  unfold offsideCross
  have hmod_A_hi : 5 * (n : ℤ) ≤ 12 * (j0 : ℤ) →
      (12 * (j0 : ℤ) - 5 * (n : ℤ)) % (12 * (n : ℤ)) = 12 * (j0 : ℤ) - 5 * (n : ℤ) :=
    fun h => Int.emod_eq_of_lt (by omega) (by omega)
  have hmod_A_lo : 12 * (j0 : ℤ) < 5 * (n : ℤ) →
      (12 * (j0 : ℤ) - 5 * (n : ℤ)) % (12 * (n : ℤ)) = 12 * (j0 : ℤ) + 7 * (n : ℤ) := by
    intro h
    have : 12 * (j0 : ℤ) - 5 * (n : ℤ) = (12 * (j0 : ℤ) + 7 * (n : ℤ)) + (-1) * (12 * (n : ℤ)) := by ring
    rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  have hmod_B_hi : (n : ℤ) ≤ 12 * (j1 : ℤ) →
      (12 * (j1 : ℤ) - (n : ℤ)) % (12 * (n : ℤ)) = 12 * (j1 : ℤ) - (n : ℤ) :=
    fun h => Int.emod_eq_of_lt (by omega) (by omega)
  have hmod_B_lo : 12 * (j1 : ℤ) < (n : ℤ) →
      (12 * (j1 : ℤ) - (n : ℤ)) % (12 * (n : ℤ)) = 12 * (j1 : ℤ) + 11 * (n : ℤ) := by
    intro h
    have : 12 * (j1 : ℤ) - (n : ℤ) = (12 * (j1 : ℤ) + 11 * (n : ℤ)) + (-1) * (12 * (n : ℤ)) := by ring
    rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  have hmod_D : ∀ x : ℤ, (-12 * (n : ℤ) ≤ x ∧ x < 24 * (n : ℤ)) →
      (x < 0 → x % (12 * (n : ℤ)) = x + 12 * (n : ℤ)) ∧
      (0 ≤ x ∧ x < 12 * (n : ℤ) → x % (12 * (n : ℤ)) = x) ∧
      (12 * (n : ℤ) ≤ x → x % (12 * (n : ℤ)) = x - 12 * (n : ℤ)) := by
    intro x hx
    refine ⟨fun h => ?_, fun h => Int.emod_eq_of_lt h.1 h.2, fun h => ?_⟩
    · have : x = (x + 12 * (n : ℤ)) + (-1) * (12 * (n : ℤ)) := by ring
      conv_lhs => rw [this]
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    · have : x = (x - 12 * (n : ℤ)) + 1 * (12 * (n : ℤ)) := by ring
      conv_lhs => rw [this]
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  have hD := hmod_D (4 * (n : ℤ) + 12 * ((j1 : ℤ) - (j0 : ℤ))) (by omega)
  by_cases hA : 12 * j0 < 5 * n <;> by_cases hB : 12 * j1 < n
  · simp only [hA, hB, ↓reduceIte]
    rw [hmod_A_lo (by omega), hmod_B_lo (by omega)]
    have hD1 : 0 ≤ 4 * (n : ℤ) + 12 * ((j1 : ℤ) - (j0 : ℤ)) ∨ 4 * (n : ℤ) + 12 * ((j1 : ℤ) - (j0 : ℤ)) < 0 := le_or_gt _ _
    rcases hD1 with hd | hd
    · rw [hD.2.1 ⟨hd, by omega⟩]; constructor <;> intro h <;> omega
    · rw [hD.1 hd]; constructor <;> intro h <;> omega
  · simp only [hA, hB, ↓reduceIte]
    rw [hmod_A_lo (by omega), hmod_B_hi (by omega)]
    by_cases hd : 4 * (n : ℤ) + 12 * ((j1 : ℤ) - (j0 : ℤ)) < 12 * (n : ℤ)
    · by_cases hd0 : 0 ≤ 4 * (n : ℤ) + 12 * ((j1 : ℤ) - (j0 : ℤ))
      · rw [hD.2.1 ⟨hd0, hd⟩]; constructor <;> intro h <;> omega
      · rw [hD.1 (by omega)]; constructor <;> intro h <;> omega
    · rw [hD.2.2 (by omega)]; constructor <;> intro h <;> omega
  · simp only [hA, hB, ↓reduceIte]
    rw [hmod_A_hi (by omega), hmod_B_lo (by omega)]
    by_cases hd0 : 0 ≤ 4 * (n : ℤ) + 12 * ((j1 : ℤ) - (j0 : ℤ))
    · rw [hD.2.1 ⟨hd0, by omega⟩]; constructor <;> intro h <;> omega
    · rw [hD.1 (by omega)]; constructor <;> intro h <;> omega
  · simp only [hA, hB, ↓reduceIte]
    rw [hmod_A_hi (by omega), hmod_B_hi (by omega)]
    by_cases hd : 4 * (n : ℤ) + 12 * ((j1 : ℤ) - (j0 : ℤ)) < 12 * (n : ℤ)
    · by_cases hd0 : 0 ≤ 4 * (n : ℤ) + 12 * ((j1 : ℤ) - (j0 : ℤ))
      · rw [hD.2.1 ⟨hd0, hd⟩]; constructor <;> intro h <;> omega
      · rw [hD.1 (by omega)]; constructor <;> intro h <;> omega
    · rw [hD.2.2 (by omega)]; constructor <;> intro h <;> omega

/-- Arithmetic progression sum identity for descending linear counts. -/
private lemma two_mul_sum_Ico_sub (a b M : ℕ) (hab : a ≤ b) (hbM : b ≤ M + 1) :
    2 * (∑ x ∈ Finset.Ico a b, (M - x)) = (b - a) * (2 * M + 1 - a - b) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ k ih =>
    by_cases hak : a ≤ k
    · rw [Finset.sum_Ico_succ_top hak, mul_add, ih hak (by omega)]
      rw [show 2 * M + 1 - a - k = (2 * M + 1) - (a + k) by omega,
          show 2 * M + 1 - a - (k + 1) = (2 * M + 1) - (a + (k + 1)) by omega]
      zify [hak, show a ≤ k + 1 by omega, show k ≤ M by omega,
        show a + k ≤ 2 * M + 1 by omega, show a + (k + 1) ≤ 2 * M + 1 by omega]
      ring
    · have ha : a = k + 1 := by omega
      subst ha; simp

/-- Arithmetic progression sum identity for ascending linear counts. -/
private lemma two_mul_sum_Ico_sub_left (a b C : ℕ) (hab : a ≤ b) (hCa : C ≤ a) :
    2 * (∑ x ∈ Finset.Ico a b, (x - C)) = (b - a) * (a + b - 1 - 2 * C) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ k ih =>
    by_cases hak : a ≤ k
    · rw [Finset.sum_Ico_succ_top hak, mul_add, ih hak]
      by_cases haeq : a = k
      · subst haeq; simp; omega
      · rw [show a + k - 1 - 2 * C = (a + k) - (2 * C + 1) by omega,
            show a + (k + 1) - 1 - 2 * C = (a + (k + 1)) - (2 * C + 1) by omega]
        zify [hak, show a ≤ k + 1 by omega, show C ≤ k by omega,
          show 2 * C + 1 ≤ a + k by omega, show 2 * C + 1 ≤ a + (k + 1) by omega]
        ring
    · have ha : a = k + 1 := by omega
      subst ha; simp

/-- Helper: cardinality of a 2D right triangle `{x ∈ [a, b), y ∈ [x - D, B)}` (descending). -/
private lemma card_tri_desc (a b B D : ℕ) (hab : a ≤ b) (hDa : D ≤ a) (hb : b ≤ B + D + 1) :
    (((Finset.Ico a b).sigma (fun x => Finset.Ico (x - D) B)).card) * 2 =
      (b - a) * (2 * (B + D) + 1 - a - b) := by
  rw [Finset.card_sigma, mul_comm]
  have hstep : ∀ x ∈ Finset.Ico a b, (Finset.Ico (x - D) B).card = (B + D) - x := by
    intro x hx; rw [Finset.mem_Ico] at hx; rw [Nat.card_Ico]; omega
  rw [Finset.sum_congr rfl hstep]
  exact two_mul_sum_Ico_sub a b (B + D) hab (by omega)

/-- Helper: cardinality of a 2D right triangle `{x ∈ [a, b), y ∈ [C, x - D)}` (ascending). -/
private lemma card_tri_asc (a b C D : ℕ) (hab : a ≤ b) (hCa : C + D ≤ a) :
    (((Finset.Ico a b).sigma (fun x => Finset.Ico C (x - D))).card) * 2 =
      (b - a) * (a + b - 1 - 2 * (C + D)) := by
  rw [Finset.card_sigma, mul_comm]
  have hstep : ∀ x ∈ Finset.Ico a b, (Finset.Ico C (x - D)).card = x - (C + D) := by
    intro x hx; rw [Finset.mem_Ico] at hx; rw [Nat.card_Ico]; omega
  rw [Finset.sum_congr rfl hstep]
  exact two_mul_sum_Ico_sub_left a b (C + D) hab hCa

/-- Exact closed form for `4 * (p01OffSet n).card` for all `n ≥ 3`. -/
theorem p01OffSet_card {n : ℕ} (hn : 3 ≤ n) :
    4 * ((p01OffSet n).card : ℤ) = (n : ℤ) ^ 2 +
      match n % 12 with
      | 0 => -104 * ((n / 12 : ℕ) : ℤ) + 20
      | 1 | 11 => -1
      | 2 | 4 | 8 | 10 => 0
      | 3 | 9 => -2 * (n : ℤ) + 1
      | 5 | 7 => 3
      | 6 => -2 * (n : ℤ)
      | _ => 0 := by
  have hn0 : 0 < n := by omega
  set q := n / 12
  set r := n % 12
  have hqr : n = 12 * q + r := by omega
  have hrlt : r < 12 := Nat.mod_lt n (by omega)
  -- Split p01OffSet n into disjoint Region+ and Region-!
  let Rpos : Finset (Fin n × Fin n) := Finset.univ.filter fun p =>
    5 * n < 12 * p.1.val ∧ 12 * p.1.val < 11 * n ∧ 12 * p.1.val < 12 * p.2.val + 4 * n ∧
    12 * p.2.val < 7 * n ∧ 12 * p.1.val ≠ 7 * n ∧ 12 * p.2.val ≠ 5 * n
  let Rneg : Finset (Fin n × Fin n) := Finset.univ.filter fun p =>
    let w0 := if 12 * p.1.val < 5 * n then p.1.val + n else p.1.val
    let w1 := if 12 * p.2.val < n then p.2.val + n else p.2.val
    11 * n < 12 * w0 ∧ 12 * w0 < 17 * n ∧ 7 * n < 12 * w1 ∧ 12 * w1 + 4 * n < 12 * w0
  have hdisj : Disjoint Rpos Rneg := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    dsimp only at h2
    split_ifs at h2 <;> omega
  have hunion : p01OffSet n = Rpos ∪ Rneg := by
    ext ⟨j0, j1⟩
    simp only [p01OffSet, Rpos, Rneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact offsideCross_iff_regions hn0 j0.isLt j1.isLt
  have hsplit : (p01OffSet n).card = Rpos.card + Rneg.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  -- Helper to count Rpos_raw (without side exclusions) and Rneg via sigma-bijections!
  let RposRaw : Finset (Fin n × Fin n) := Finset.univ.filter fun p =>
    5 * n < 12 * p.1.val ∧ 12 * p.1.val < 11 * n ∧ 12 * p.1.val < 12 * p.2.val + 4 * n ∧ 12 * p.2.val < 7 * n
  have hRpos_rel : Rpos.card + (if r = 0 then 8 * q - 3 else 0) = RposRaw.card := by
    split_ifs with hr0
    · have hq1 : 1 ≤ q := by omega
      have hsub : Rpos ⊆ RposRaw := by
        intro p hp; simp only [Rpos, RposRaw, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega
      have hsdiff : RposRaw \ Rpos =
          (Finset.univ.filter (fun p : Fin n × Fin n =>
            5 * n < 12 * p.1.val ∧ 12 * p.1.val < 11 * n ∧ 12 * p.1.val < 12 * p.2.val + 4 * n ∧
            12 * p.2.val < 7 * n ∧ (12 * p.1.val = 7 * n ∨ 12 * p.2.val = 5 * n))) := by
        ext p; simp only [Rpos, RposRaw, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      let E1 : Finset (Fin n × Fin n) :=
        ((Finset.univ : Finset (Fin n)).filter (fun b => 3 * q < b.val ∧ b.val < 7 * q)).image
          (fun b => (⟨7 * q, by omega⟩, b))
      let E2 : Finset (Fin n × Fin n) :=
        ((Finset.univ : Finset (Fin n)).filter (fun a => 5 * q < a.val ∧ a.val < 9 * q)).image
          (fun a => (a, ⟨5 * q, by omega⟩))
      have hEeq : RposRaw \ Rpos = E1 ∪ E2 := by
        rw [hsdiff]; ext ⟨a, b⟩
        simp only [E1, E2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, Prod.mk.injEq, Fin.ext_iff]
        constructor
        · rintro ⟨h1, h2, h3, h4, h5 | h6⟩
          · left; exact ⟨b, ⟨by omega, by omega⟩, by omega, rfl⟩
          · right; exact ⟨a, ⟨by omega, by omega⟩, rfl, by omega⟩
        · rintro (⟨y, ⟨hy1, hy2⟩, ha, hb⟩ | ⟨x, ⟨hx1, hx2⟩, ha, hb⟩)
          · exact ⟨by omega, by omega, by omega, by omega, Or.inl (by omega)⟩
          · exact ⟨by omega, by omega, by omega, by omega, Or.inr (by omega)⟩
      have hE1_card : E1.card = 4 * q - 1 := by
        rw [Finset.card_image_of_injOn (fun y1 _ y2 _ h => by simpa [Prod.mk.injEq] using h)]
        have hbij : ((Finset.univ : Finset (Fin n)).filter (fun b => 3 * q < b.val ∧ b.val < 7 * q)).card =
            (Finset.Ioo (3 * q) (7 * q)).card := by
          refine Finset.card_bij (fun b _ => b.val) ?_ ?_ ?_
          · intro b hb; have := (Finset.mem_filter.mp hb).2; exact Finset.mem_Ioo.mpr (by omega)
          · intro a _ b _ h; exact Fin.ext h
          · intro m hm; have := Finset.mem_Ioo.mp hm
            exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
        rw [hbij, Nat.card_Ioo]; omega
      have hE2_card : E2.card = 4 * q - 1 := by
        rw [Finset.card_image_of_injOn (fun x1 _ x2 _ h => by simpa [Prod.mk.injEq] using h)]
        have hbij : ((Finset.univ : Finset (Fin n)).filter (fun a => 5 * q < a.val ∧ a.val < 9 * q)).card =
            (Finset.Ioo (5 * q) (9 * q)).card := by
          refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
          · intro a ha; have := (Finset.mem_filter.mp ha).2; exact Finset.mem_Ioo.mpr (by omega)
          · intro a _ b _ h; exact Fin.ext h
          · intro m hm; have := Finset.mem_Ioo.mp hm
            exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
        rw [hbij, Nat.card_Ioo]; omega
      have hEint : E1 ∩ E2 = {(⟨7 * q, by omega⟩, ⟨5 * q, by omega⟩)} := by
        ext ⟨a, b⟩
        simp only [E1, E2, Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
        constructor
        · rintro ⟨⟨y, _, ha, _⟩, ⟨x, _, _, hb⟩⟩; exact ⟨ha.symm, hb.symm⟩
        · rintro ⟨ha, hb⟩
          exact ⟨⟨⟨5 * q, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, ha.symm, hb.symm⟩,
                 ⟨⟨7 * q, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, ha.symm, hb.symm⟩⟩
      have hcard_sd : (RposRaw \ Rpos).card = 8 * q - 3 := by
        have hu := Finset.card_union_add_card_inter E1 E2
        rw [← hEeq, hE1_card, hE2_card, hEint, Finset.card_singleton] at hu
        omega
      have hcs := Finset.card_sdiff_add_card_eq_card hsub
      omega
    · have heq : Rpos = RposRaw := by
        ext ⟨a, b⟩; simp only [Rpos, RposRaw, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> intro h <;> omega
      rw [heq]; omega
  -- Exact closed forms of RposRaw and Rneg via bijection to sigma triangles (already cast to ℤ)!
  have hbij_pos : ∀ (A0 B0 B1 D : ℕ),
      (∀ x y : ℕ, (x < n ∧ y < n ∧ 5 * n < 12 * x ∧ 12 * x < 11 * n ∧ 12 * x < 12 * y + 4 * n ∧ 12 * y < 7 * n) ↔
        (A0 ≤ x ∧ x < B0 ∧ x - D ≤ y ∧ y < B1)) →
      A0 ≤ B0 → D ≤ A0 → B0 ≤ B1 + D + 1 → A0 + B0 ≤ 2 * (B1 + D) + 1 →
      2 * (RposRaw.card : ℤ) = ((B0 : ℤ) - A0) * (2 * ((B1 : ℤ) + D) + 1 - A0 - B0) := by
    intro A0 B0 B1 D hiff hAB hDA hB0 hle
    have hcard : RposRaw.card = ((Finset.Ico A0 B0).sigma (fun x => Finset.Ico (x - D) B1)).card := by
      refine Finset.card_bij (fun p _ => ⟨p.1.val, p.2.val⟩) ?_ ?_ ?_
      · intro p hp
        have hf := (Finset.mem_filter.mp hp).2
        have h := (hiff p.1.val p.2.val).mp ⟨p.1.isLt, p.2.isLt, hf⟩
        exact Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨h.1, h.2.1⟩, Finset.mem_Ico.mpr ⟨h.2.2.1, h.2.2.2⟩⟩
      · intro a _ b _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      · intro s hs
        rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Ico] at hs
        have h := (hiff s.1 s.2).mpr ⟨hs.1.1, hs.1.2, hs.2.1, hs.2.2⟩
        exact ⟨(⟨s.1, h.1⟩, ⟨s.2, h.2.1⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.2⟩, rfl⟩
    have hnat : 2 * RposRaw.card = (B0 - A0) * ((2 * (B1 + D) + 1) - (A0 + B0)) := by
      rw [hcard, mul_comm, card_tri_desc A0 B0 B1 D hAB hDA hB0]
      congr 1; omega
    have hz : (2 * RposRaw.card : ℤ) = ((B0 - A0 : ℕ) : ℤ) * (((2 * (B1 + D) + 1) - (A0 + B0) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub hAB, Nat.cast_sub hle] at hz
    push_cast at hz ⊢; linarith
  have hbij_neg : ∀ (C0 D0 C1 D : ℕ),
      (∀ w0 w1 : ℕ, (11 * n < 12 * w0 ∧ 12 * w0 < 17 * n ∧ 7 * n < 12 * w1 ∧ 12 * w1 + 4 * n < 12 * w0) ↔
        (C0 ≤ w0 ∧ w0 < D0 ∧ C1 ≤ w1 ∧ w1 < w0 - D)) →
      C0 ≤ D0 → C1 + D ≤ C0 → 2 * (C1 + D) + 1 ≤ C0 + D0 →
      2 * (Rneg.card : ℤ) = ((D0 : ℤ) - C0) * ((C0 : ℤ) + D0 - 1 - 2 * ((C1 : ℤ) + D)) := by
    intro C0 D0 C1 D hiff hCD hC1 hle
    have hcard : Rneg.card = ((Finset.Ico C0 D0).sigma (fun w0 => Finset.Ico C1 (w0 - D))).card := by
      refine Finset.card_bij
        (fun p _ => ⟨if 12 * p.1.val < 5 * n then p.1.val + n else p.1.val,
                     if 12 * p.2.val < n then p.2.val + n else p.2.val⟩) ?_ ?_ ?_
      · intro p hp
        have hf := (Finset.mem_filter.mp hp).2
        dsimp only at hf
        have h := (hiff _ _).mp hf
        exact Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨h.1, h.2.1⟩, Finset.mem_Ico.mpr ⟨h.2.2.1, h.2.2.2⟩⟩
      · intro a ha b hb h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        have ha1 := a.1.isLt; have ha2 := a.2.isLt; have hb1 := b.1.isLt; have hb2 := b.2.isLt
        have h1 : a.1 = b.1 := Fin.ext (by split_ifs at h <;> omega)
        have h2 : a.2 = b.2 := Fin.ext (by split_ifs at h <;> omega)
        exact Prod.ext h1 h2
      · intro s hs
        rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Ico] at hs
        have h := (hiff s.1 s.2).mpr ⟨hs.1.1, hs.1.2, hs.2.1, hs.2.2⟩
        let x0 : ℕ := if s.1 < n then s.1 else s.1 - n
        let x1 : ℕ := if s.2 < n then s.2 else s.2 - n
        have hx0 : x0 < n := by dsimp [x0]; split_ifs <;> omega
        have hx1 : x1 < n := by dsimp [x1]; split_ifs <;> omega
        have hw0 : (if 12 * x0 < 5 * n then x0 + n else x0) = s.1 := by dsimp [x0]; split_ifs <;> omega
        have hw1 : (if 12 * x1 < n then x1 + n else x1) = s.2 := by dsimp [x1]; split_ifs <;> omega
        refine ⟨(⟨x0, hx0⟩, ⟨x1, hx1⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only; rw [hw0, hw1]; exact h
        · dsimp only; rw [hw0, hw1]
    have hnat : 2 * Rneg.card = (D0 - C0) * ((C0 + D0) - (2 * (C1 + D) + 1)) := by
      rw [hcard, mul_comm, card_tri_asc C0 D0 C1 D hCD hC1]
      congr 1; omega
    have hz : (2 * Rneg.card : ℤ) = ((D0 - C0 : ℕ) : ℤ) * (((C0 + D0) - (2 * (C1 + D) + 1) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub hCD, Nat.cast_sub hle] at hz
    push_cast at hz ⊢; linarith
  have hsplitZ : ((p01OffSet n).card : ℤ) = (Rpos.card : ℤ) + (Rneg.card : ℤ) := by exact_mod_cast hsplit
  -- Case split on r ∈ {0..11}!
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨
      r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases hr_cases with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · -- r = 0 (q ≥ 1)
    have hq1 : 1 ≤ q := by omega
    have hPnat : 2 * RposRaw.card = (6 * q - 1) * (6 * q - 2) := by
      have hcard : RposRaw.card = ((Finset.Ico (5 * q + 1) (11 * q)).sigma (fun x => Finset.Ico (x + 1 - 4 * q) (7 * q))).card := by
        refine Finset.card_bij (fun p _ => ⟨p.1.val, p.2.val⟩) ?_ ?_ ?_
        · intro p hp; have hf := (Finset.mem_filter.mp hp).2; have h1 := p.1.isLt; have h2 := p.2.isLt
          exact Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩, Finset.mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩
        · intro a _ b _ h; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
        · intro s hs; rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Ico] at hs
          exact ⟨(⟨s.1, by omega⟩, ⟨s.2, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
      rw [hcard, Finset.card_sigma]
      have hstep : ∀ x ∈ Finset.Ico (5 * q + 1) (11 * q), (Finset.Ico (x + 1 - 4 * q) (7 * q)).card = (11 * q - 1) - x := by
        intro x hx; rw [Finset.mem_Ico] at hx; rw [Nat.card_Ico]; omega
      rw [Finset.sum_congr rfl hstep, two_mul_sum_Ico_sub (5 * q + 1) (11 * q) (11 * q - 1) (by omega) (by omega)]
      congr 1 <;> omega
    have hP : 2 * (RposRaw.card : ℤ) = (6 * (q : ℤ) - 1) * (6 * (q : ℤ) - 2) := by
      have hz : (2 * RposRaw.card : ℤ) = ((6 * q - 1 : ℕ) : ℤ) * ((6 * q - 2 : ℕ) : ℤ) := by exact_mod_cast hPnat
      rw [Nat.cast_sub (by omega : 1 ≤ 6 * q), Nat.cast_sub (by omega : 2 ≤ 6 * q)] at hz
      push_cast at hz ⊢; linarith
    have hN := hbij_neg (11 * q + 1) (17 * q) (7 * q + 1) (4 * q) (by intro w0 w1; omega) (by omega) (by omega) (by omega)
    have hR : (Rpos.card : ℤ) + (8 * (q : ℤ) - 3) = (RposRaw.card : ℤ) := by
      simp only [hr, ↓reduceIte] at hRpos_rel
      have hz : (Rpos.card : ℤ) + ((8 * q - 3 : ℕ) : ℤ) = (RposRaw.card : ℤ) := by exact_mod_cast hRpos_rel
      rw [Nat.cast_sub (by omega : 3 ≤ 8 * q)] at hz; push_cast at hz ⊢; linarith
    have hnZ : (n : ℤ) = 12 * (q : ℤ) := by exact_mod_cast (show n = 12 * q by omega)
    rw [hr]; change 4 * ((p01OffSet n).card : ℤ) = (n : ℤ) ^ 2 + (-104 * (q : ℤ) + 20)
    push_cast at hP hN; linear_combination 4 * hsplitZ + 4 * hR + 2 * hP + 2 * hN - ((n : ℤ) + 12 * q) * (hnZ)
  · -- r = 1 (q ≥ 1)
    have hq1 : 1 ≤ q := by omega
    have hP := hbij_pos (5 * q + 1) (11 * q + 1) (7 * q + 1) (4 * q) (by intro x y; omega) (by omega) (by omega) (by omega) (by omega)
    have hN := hbij_neg (11 * q + 1) (17 * q + 2) (7 * q + 1) (4 * q) (by intro w0 w1; omega) (by omega) (by omega) (by omega)
    have hR : (Rpos.card : ℤ) = (RposRaw.card : ℤ) := by rw [hr] at hRpos_rel; norm_num at hRpos_rel; exact_mod_cast hRpos_rel
    have hnZ : (n : ℤ) = 12 * (q : ℤ) + 1 := by exact_mod_cast (show n = 12 * q + 1 by omega)
    rw [hr]; change 4 * ((p01OffSet n).card : ℤ) = (n : ℤ) ^ 2 + (-1); push_cast at hP hN; rw [hnZ]; linear_combination 4 * hsplitZ + 4 * hR + 2 * hP + 2 * hN
  · -- r = 2 (q ≥ 1)
    have hq1 : 1 ≤ q := by omega
    have hP := hbij_pos (5 * q + 1) (11 * q + 2) (7 * q + 2) (4 * q) (by intro x y; omega) (by omega) (by omega) (by omega) (by omega)
    have hN := hbij_neg (11 * q + 2) (17 * q + 3) (7 * q + 2) (4 * q) (by intro w0 w1; omega) (by omega) (by omega) (by omega)
    have hR : (Rpos.card : ℤ) = (RposRaw.card : ℤ) := by rw [hr] at hRpos_rel; norm_num at hRpos_rel; exact_mod_cast hRpos_rel
    have hnZ : (n : ℤ) = 12 * (q : ℤ) + 2 := by exact_mod_cast (show n = 12 * q + 2 by omega)
    rw [hr]; change 4 * ((p01OffSet n).card : ℤ) = (n : ℤ) ^ 2 + 0; push_cast at hP hN; rw [hnZ]; linear_combination 4 * hsplitZ + 4 * hR + 2 * hP + 2 * hN
  · -- r = 3 (q ≥ 0)
    have hP := hbij_pos (5 * q + 2) (11 * q + 3) (7 * q + 2) (4 * q) (by intro x y; omega) (by omega) (by omega) (by omega) (by omega)
    have hN := hbij_neg (11 * q + 3) (17 * q + 5) (7 * q + 2) (4 * q + 1) (by intro w0 w1; omega) (by omega) (by omega) (by omega)
    have hR : (Rpos.card : ℤ) = (RposRaw.card : ℤ) := by rw [hr] at hRpos_rel; norm_num at hRpos_rel; exact_mod_cast hRpos_rel
    have hnZ : (n : ℤ) = 12 * (q : ℤ) + 3 := by exact_mod_cast (show n = 12 * q + 3 by omega)
    rw [hr]; change 4 * ((p01OffSet n).card : ℤ) = (n : ℤ) ^ 2 + (-2 * (n : ℤ) + 1); push_cast at hP hN; rw [hnZ]; linear_combination 4 * hsplitZ + 4 * hR + 2 * hP + 2 * hN
  · -- r = 4 (q ≥ 0)
    have hP := hbij_pos (5 * q + 2) (11 * q + 4) (7 * q + 3) (4 * q + 1) (by intro x y; omega) (by omega) (by omega) (by omega) (by omega)
    have hN := hbij_neg (11 * q + 4) (17 * q + 6) (7 * q + 3) (4 * q + 1) (by intro w0 w1; omega) (by omega) (by omega) (by omega)
    have hR : (Rpos.card : ℤ) = (RposRaw.card : ℤ) := by rw [hr] at hRpos_rel; norm_num at hRpos_rel; exact_mod_cast hRpos_rel
    have hnZ : (n : ℤ) = 12 * (q : ℤ) + 4 := by exact_mod_cast (show n = 12 * q + 4 by omega)
    rw [hr]; change 4 * ((p01OffSet n).card : ℤ) = (n : ℤ) ^ 2 + 0; push_cast at hP hN; rw [hnZ]; linear_combination 4 * hsplitZ + 4 * hR + 2 * hP + 2 * hN
  · -- r = 5 (q ≥ 0)
    have hP := hbij_pos (5 * q + 3) (11 * q + 5) (7 * q + 3) (4 * q + 1) (by intro x y; omega) (by omega) (by omega) (by omega) (by omega)
    have hN := hbij_neg (11 * q + 5) (17 * q + 8) (7 * q + 3) (4 * q + 1) (by intro w0 w1; omega) (by omega) (by omega) (by omega)
    have hR : (Rpos.card : ℤ) = (RposRaw.card : ℤ) := by rw [hr] at hRpos_rel; norm_num at hRpos_rel; exact_mod_cast hRpos_rel
    have hnZ : (n : ℤ) = 12 * (q : ℤ) + 5 := by exact_mod_cast (show n = 12 * q + 5 by omega)
    rw [hr]; change 4 * ((p01OffSet n).card : ℤ) = (n : ℤ) ^ 2 + 3; push_cast at hP hN; rw [hnZ]; linear_combination 4 * hsplitZ + 4 * hR + 2 * hP + 2 * hN
  · -- r = 6 (q ≥ 0)
    have hP := hbij_pos (5 * q + 3) (11 * q + 6) (7 * q + 4) (4 * q + 1) (by intro x y; omega) (by omega) (by omega) (by omega) (by omega)
    have hN := hbij_neg (11 * q + 6) (17 * q + 9) (7 * q + 4) (4 * q + 2) (by intro w0 w1; omega) (by omega) (by omega) (by omega)
    have hR : (Rpos.card : ℤ) = (RposRaw.card : ℤ) := by rw [hr] at hRpos_rel; norm_num at hRpos_rel; exact_mod_cast hRpos_rel
    have hnZ : (n : ℤ) = 12 * (q : ℤ) + 6 := by exact_mod_cast (show n = 12 * q + 6 by omega)
    rw [hr]; change 4 * ((p01OffSet n).card : ℤ) = (n : ℤ) ^ 2 + (-2 * (n : ℤ)); push_cast at hP hN; rw [hnZ]; linear_combination 4 * hsplitZ + 4 * hR + 2 * hP + 2 * hN
  · -- r = 7 (q ≥ 0)
    have hP := hbij_pos (5 * q + 3) (11 * q + 7) (7 * q + 5) (4 * q + 2) (by intro x y; omega) (by omega) (by omega) (by omega) (by omega)
    have hN := hbij_neg (11 * q + 7) (17 * q + 10) (7 * q + 5) (4 * q + 2) (by intro w0 w1; omega) (by omega) (by omega) (by omega)
    have hR : (Rpos.card : ℤ) = (RposRaw.card : ℤ) := by rw [hr] at hRpos_rel; norm_num at hRpos_rel; exact_mod_cast hRpos_rel
    have hnZ : (n : ℤ) = 12 * (q : ℤ) + 7 := by exact_mod_cast (show n = 12 * q + 7 by omega)
    rw [hr]; change 4 * ((p01OffSet n).card : ℤ) = (n : ℤ) ^ 2 + 3; push_cast at hP hN; rw [hnZ]; linear_combination 4 * hsplitZ + 4 * hR + 2 * hP + 2 * hN
  · -- r = 8 (q ≥ 0)
    have hP := hbij_pos (5 * q + 4) (11 * q + 8) (7 * q + 5) (4 * q + 2) (by intro x y; omega) (by omega) (by omega) (by omega) (by omega)
    have hN := hbij_neg (11 * q + 8) (17 * q + 12) (7 * q + 5) (4 * q + 2) (by intro w0 w1; omega) (by omega) (by omega) (by omega)
    have hR : (Rpos.card : ℤ) = (RposRaw.card : ℤ) := by rw [hr] at hRpos_rel; norm_num at hRpos_rel; exact_mod_cast hRpos_rel
    have hnZ : (n : ℤ) = 12 * (q : ℤ) + 8 := by exact_mod_cast (show n = 12 * q + 8 by omega)
    rw [hr]; change 4 * ((p01OffSet n).card : ℤ) = (n : ℤ) ^ 2 + 0; push_cast at hP hN; rw [hnZ]; linear_combination 4 * hsplitZ + 4 * hR + 2 * hP + 2 * hN
  · -- r = 9 (q ≥ 0)
    have hP := hbij_pos (5 * q + 4) (11 * q + 9) (7 * q + 6) (4 * q + 2) (by intro x y; omega) (by omega) (by omega) (by omega) (by omega)
    have hN := hbij_neg (11 * q + 9) (17 * q + 13) (7 * q + 6) (4 * q + 3) (by intro w0 w1; omega) (by omega) (by omega) (by omega)
    have hR : (Rpos.card : ℤ) = (RposRaw.card : ℤ) := by rw [hr] at hRpos_rel; norm_num at hRpos_rel; exact_mod_cast hRpos_rel
    have hnZ : (n : ℤ) = 12 * (q : ℤ) + 9 := by exact_mod_cast (show n = 12 * q + 9 by omega)
    rw [hr]; change 4 * ((p01OffSet n).card : ℤ) = (n : ℤ) ^ 2 + (-2 * (n : ℤ) + 1); push_cast at hP hN; rw [hnZ]; linear_combination 4 * hsplitZ + 4 * hR + 2 * hP + 2 * hN
  · -- r = 10 (q ≥ 0)
    have hP := hbij_pos (5 * q + 5) (11 * q + 10) (7 * q + 6) (4 * q + 3) (by intro x y; omega) (by omega) (by omega) (by omega) (by omega)
    have hN := hbij_neg (11 * q + 10) (17 * q + 15) (7 * q + 6) (4 * q + 3) (by intro w0 w1; omega) (by omega) (by omega) (by omega)
    have hR : (Rpos.card : ℤ) = (RposRaw.card : ℤ) := by rw [hr] at hRpos_rel; norm_num at hRpos_rel; exact_mod_cast hRpos_rel
    have hnZ : (n : ℤ) = 12 * (q : ℤ) + 10 := by exact_mod_cast (show n = 12 * q + 10 by omega)
    rw [hr]; change 4 * ((p01OffSet n).card : ℤ) = (n : ℤ) ^ 2 + 0; push_cast at hP hN; rw [hnZ]; linear_combination 4 * hsplitZ + 4 * hR + 2 * hP + 2 * hN
  · -- r = 11 (q ≥ 0)
    have hP := hbij_pos (5 * q + 5) (11 * q + 11) (7 * q + 7) (4 * q + 3) (by intro x y; omega) (by omega) (by omega) (by omega) (by omega)
    have hN := hbij_neg (11 * q + 11) (17 * q + 16) (7 * q + 7) (4 * q + 3) (by intro w0 w1; omega) (by omega) (by omega) (by omega)
    have hR : (Rpos.card : ℤ) = (RposRaw.card : ℤ) := by rw [hr] at hRpos_rel; norm_num at hRpos_rel; exact_mod_cast hRpos_rel
    have hnZ : (n : ℤ) = 12 * (q : ℤ) + 11 := by exact_mod_cast (show n = 12 * q + 11 by omega)
    rw [hr]; change 4 * ((p01OffSet n).card : ℤ) = (n : ℤ) ^ 2 + (-1); push_cast at hP hN; rw [hnZ]; linear_combination 4 * hsplitZ + 4 * hR + 2 * hP + 2 * hN



end A338123P01

namespace A338123Spor
open A338123Geom

/-! ### Part 3B: Exact 60-grid sporadic classification (`H6a`) -/

/-- Exact real sine identity `sin(π/10) + sin(π/6) = sin(3π/10)`. -/
lemma sin_pi_div_ten_add_sin_pi_div_six :
    Real.sin (Real.pi / 10) + Real.sin (Real.pi / 6) = Real.sin (3 * Real.pi / 10) := by
  set θ := Real.pi / 5
  have hθ : θ = Real.pi / 5 := rfl
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos, hθ])
  have h32 : Real.sin (3 * θ) = Real.sin (2 * θ) := by
    rw [show 3 * θ = Real.pi - 2 * θ by simp [θ]; ring, Real.sin_pi_sub]
  have h3 : Real.sin (3 * θ) = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := by
    rw [show 3 * θ = 2 * θ + θ by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul']
    have := Real.cos_sq_add_sin_sq θ; nlinarith
  have h2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hquad : 4 * Real.cos θ ^ 2 - 2 * Real.cos θ - 1 = 0 := by
    have hc := Real.cos_sq_add_sin_sq θ
    have h0 : Real.sin θ * (4 * Real.cos θ ^ 2 - 2 * Real.cos θ - 1) = 0 := by nlinarith
    exact (mul_eq_zero.mp h0).resolve_left hsin_pos.ne'
  have hs1 : Real.sin (Real.pi / 10) = 2 * Real.cos θ ^ 2 - 1 := by
    rw [show Real.pi / 10 = Real.pi / 2 - 2 * θ by simp [θ]; ring, Real.sin_pi_div_two_sub, Real.cos_two_mul]
  have hs3 : Real.sin (3 * Real.pi / 10) = Real.cos θ := by
    rw [show 3 * Real.pi / 10 = Real.pi / 2 - θ by simp [θ]; ring, Real.sin_pi_div_two_sub]
  rw [hs1, hs3, Real.sin_pi_div_six]; linarith

/-- Coefficients of `X^16 mod Φ_60(X)` where `Φ_60(X) = X^16 + X^14 - X^10 - X^8 - X^6 + X^2 + 1`. -/
def phi60Red (i : Fin 16) : ℤ :=
  match i.val with
  | 0 => -1
  | 2 => -1
  | 6 => 1
  | 8 => 1
  | 10 => 1
  | 14 => -1
  | _ => 0

/-- Precomputed `O(1)` remainders of `X^m mod Φ_60(X)` for `m ≤ 30`. -/
def rem60Row : ℕ → List ℤ
  | 0 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2 => [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 3 => [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 4 => [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 5 => [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 7 => [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 8 => [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
  | 9 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
  | 10 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
  | 11 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
  | 12 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
  | 13 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
  | 14 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
  | 15 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 16 => [-1, 0, -1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, -1, 0]
  | 17 => [0, -1, 0, -1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, -1]
  | 18 => [1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 1, 0]
  | 19 => [0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 1]
  | 20 => [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
  | 21 => [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
  | 22 => [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
  | 23 => [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
  | 24 => [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
  | 25 => [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 26 => [-1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0]
  | 27 => [0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1]
  | 28 => [1, 0, 0, 0, -1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1, 0]
  | 29 => [0, 1, 0, 0, 0, -1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1]
  | 30 => [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => []

def rem60Vec (m : ℕ) (i : Fin 16) : ℤ := (rem60Row m).getD i.val 0

private lemma rem60Vec_zero : ∀ i : Fin 16, rem60Vec 0 i = if i.val = 0 then 1 else 0 := by decide

private lemma rem60Vec_succ :
    ∀ m : Fin 30, ∀ i : Fin 16,
      rem60Vec (m.val + 1) i =
        (if h : i.val = 0 then 0 else rem60Vec m.val ⟨i.val - 1, by omega⟩) +
        rem60Vec m.val ⟨15, by omega⟩ * phi60Red i := by
  decide

private noncomputable def zeta60 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 60)

private lemma zeta60_prim : IsPrimitiveRoot zeta60 60 := by
  simpa [zeta60] using Complex.isPrimitiveRoot_exp 60 (by norm_num)

private lemma zeta60_pow30 : zeta60 ^ 30 = -1 := by
  have h1 : zeta60 ^ 30 = Complex.exp (Real.pi * Complex.I) := by
    rw [zeta60, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h1, Complex.exp_pi_mul_I]

private lemma zeta60_phi60 :
    zeta60 ^ 16 = ∑ i : Fin 16, (phi60Red i : ℂ) * zeta60 ^ i.val := by
  set w : ℂ := zeta60 ^ 2
  have hw_prim : IsPrimitiveRoot w 30 := by
    have hw_exp : w = Complex.exp (2 * Real.pi * Complex.I / 30) := by
      simp only [w, zeta60, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hw_exp]
    exact Complex.isPrimitiveRoot_exp 30 (by norm_num)
  have hw15 : w ^ 15 = -1 := by
    have : w ^ 15 = zeta60 ^ 30 := by simp [w, ← pow_mul]
    rw [this, zeta60_pow30]
  have hfac : (w ^ 8 + w ^ 7 - w ^ 5 - w ^ 4 - w ^ 3 + w + 1) *
      (w + 1) * (w ^ 2 - w + 1) * (w ^ 4 - w ^ 3 + w ^ 2 - w + 1) = w ^ 15 + 1 := by ring
  rw [hw15] at hfac
  have hprod0 : (w ^ 8 + w ^ 7 - w ^ 5 - w ^ 4 - w ^ 3 + w + 1) *
      (w + 1) * (w ^ 2 - w + 1) * (w ^ 4 - w ^ 3 + w ^ 2 - w + 1) = 0 := by linear_combination hfac
  have hne1 : w + 1 ≠ 0 := by
    intro h
    have hw2 : w ^ 2 = 1 := by linear_combination (w - 1) * h
    have hdiv := hw_prim.dvd_of_pow_eq_one 2 hw2
    norm_num at hdiv
  have hne2 : w ^ 2 - w + 1 ≠ 0 := by
    intro h
    have hw6 : w ^ 6 = 1 := by linear_combination (w ^ 3 - 1) * (w + 1) * h
    have hdiv := hw_prim.dvd_of_pow_eq_one 6 hw6
    norm_num at hdiv
  have hne3 : w ^ 4 - w ^ 3 + w ^ 2 - w + 1 ≠ 0 := by
    intro h
    have hw10 : w ^ 10 = 1 := by linear_combination (w ^ 5 - 1) * (w + 1) * h
    have hdiv := hw_prim.dvd_of_pow_eq_one 10 hw10
    norm_num at hdiv
  have hphi : w ^ 8 + w ^ 7 - w ^ 5 - w ^ 4 - w ^ 3 + w + 1 = 0 := by
    rcases mul_eq_zero.mp hprod0 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_right hne1
      · exact absurd h2 hne2
    · exact absurd h3 hne3
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [phi60Red, Fin.val_zero, Fin.val_succ, pow_zero, Int.cast_neg, Int.cast_one, Int.cast_zero,
    zero_mul, add_zero, zero_add]
  have h2 : zeta60 ^ 2 = w := rfl
  have h6 : zeta60 ^ 6 = w ^ 3 := by rw [← h2, ← pow_mul]
  have h8 : zeta60 ^ 8 = w ^ 4 := by rw [← h2, ← pow_mul]
  have h10 : zeta60 ^ 10 = w ^ 5 := by rw [← h2, ← pow_mul]
  have h14 : zeta60 ^ 14 = w ^ 7 := by rw [← h2, ← pow_mul]
  have h16 : zeta60 ^ 16 = w ^ 8 := by rw [← h2, ← pow_mul]
  rw [h2, h6, h8, h10, h14, h16]
  linear_combination hphi

private lemma zeta60_pow_eq_rem60Vec {m : ℕ} (hm : m ≤ 30) :
    zeta60 ^ m = ∑ i : Fin 16, (rem60Vec m i : ℂ) * zeta60 ^ i.val := by
  induction m with
  | zero =>
    rw [pow_zero, Finset.sum_eq_single (0 : Fin 16)]
    · simp [rem60Vec_zero]
    · intro i _ hi; simp [rem60Vec_zero, show i.val ≠ 0 from fun h => hi (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ m ih =>
    rw [pow_succ', ih (by omega), Finset.mul_sum]
    have hstep : ∑ i : Fin 16, zeta60 * ((rem60Vec m i : ℂ) * zeta60 ^ i.val) =
        (∑ i : Fin 15, (rem60Vec m i.castSucc : ℂ) * zeta60 ^ (i.val + 1)) +
        (rem60Vec m ⟨15, by omega⟩ : ℂ) * zeta60 ^ 16 := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ', Fin.val_castSucc]; ring
      · rw [pow_succ']; simp [Fin.last]; ring
    rw [hstep, zeta60_phi60, Finset.mul_sum]
    have hshift : ∑ i : Fin 16, (rem60Vec (m + 1) i : ℂ) * zeta60 ^ i.val =
        (∑ i : Fin 16, ((if h : i.val = 0 then (0 : ℤ) else rem60Vec m ⟨i.val - 1, by omega⟩) : ℂ) * zeta60 ^ i.val) +
        (∑ i : Fin 16, ((rem60Vec m ⟨15, by omega⟩ * phi60Red i : ℤ) : ℂ) * zeta60 ^ i.val) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [rem60Vec_succ ⟨m, by omega⟩ i]
      split_ifs <;> push_cast <;> ring
    rw [hshift]
    congr 1
    · symm
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceDIte, Int.cast_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      congr 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring

private lemma zeta60_linIndep (v : Fin 16 → ℤ)
    (h0 : ∑ i : Fin 16, (v i : ℂ) * zeta60 ^ i.val = 0) :
    ∀ i : Fin 16, v i = 0 := by
  let P : Polynomial ℚ := ∑ i : Fin 16, Polynomial.C (v i : ℚ) * Polynomial.X ^ i.val
  have hP0 : Polynomial.aeval zeta60 P = 0 := by
    simp only [P, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      eq_ratCast, Rat.cast_intCast]
    exact h0
  have hPcoeff : ∀ i : Fin 16, P.coeff i.val = (v i : ℚ) := by
    intro i
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [show i.val ≠ j.val from fun h => hji (Fin.ext h.symm)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hPdeg : P.natDegree < 16 := by
    have hle : P.natDegree ≤ 15 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      calc (Polynomial.C (v i : ℚ) * Polynomial.X ^ i.val).natDegree
          ≤ (Polynomial.C (v i : ℚ)).natDegree + (Polynomial.X ^ i.val).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + i.val := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        _ ≤ 15 := by omega
    omega
  have hPhi_dvd : Polynomial.cyclotomic 60 ℚ ∣ P := by
    have hroot : Polynomial.aeval zeta60 (Polynomial.cyclotomic 60 ℚ) = 0 := by
      have h1 : (Polynomial.cyclotomic 60 ℂ).eval zeta60 = 0 := zeta60_prim.isRoot_cyclotomic (by norm_num)
      rw [← Polynomial.map_cyclotomic 60 (algebraMap ℚ ℂ), Polynomial.eval_map, ← Polynomial.aeval_def] at h1
      exact h1
    have hmin : minpoly ℚ zeta60 = Polynomial.cyclotomic 60 ℚ :=
      (minpoly.eq_of_irreducible_of_monic (Polynomial.cyclotomic.irreducible_rat (by norm_num))
        hroot (Polynomial.cyclotomic.monic 60 ℚ)).symm
    rw [← hmin]
    exact minpoly.dvd ℚ zeta60 hP0
  have hPzero : P = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hPhi_dvd hne
    rw [Polynomial.natDegree_cyclotomic] at hle
    have htot : Nat.totient 60 = 16 := by decide
    omega
  intro i
  have hci : (v i : ℚ) = 0 := by rw [← hPcoeff i, hPzero, Polynomial.coeff_zero]
  exact_mod_cast hci

/-- Fast `Bool` short-circuiting check over all `560` triples `1 ≤ p ≤ q < r ≤ 15`. -/
private def checkRem60RowEq (p q r : ℕ) : Bool :=
  (List.range 16).all fun i =>
    (rem60Row p).getD i 0 + (rem60Row (30 - p)).getD i 0 +
    (rem60Row q).getD i 0 + (rem60Row (30 - q)).getD i 0 ==
    (rem60Row r).getD i 0 + (rem60Row (30 - r)).getD i 0

private def checkRem60AllB : Bool :=
  (List.range 16).all fun p =>
    if p < 1 then true else
    (List.range 16).all fun q =>
      if q < p then true else
      (List.range 16).all fun r =>
        if r ≤ q then true else
        !checkRem60RowEq p q r || (p + q == 10 && r == 10 + p) || (p == 3 && q == 5 && r == 9)

private lemma checkRem60AllB_eq_true : checkRem60AllB = true := by decide

private lemma rem60_triples_decide :
    ∀ p q r : Fin 16, 1 ≤ p.val → p.val ≤ q.val → q.val < r.val →
      (∀ i : Fin 16, rem60Vec p.val i + rem60Vec (30 - p.val) i +
                     rem60Vec q.val i + rem60Vec (30 - q.val) i -
                     rem60Vec r.val i - rem60Vec (30 - r.val) i = 0) →
      (p.val + q.val = 10 ∧ r.val = 10 + p.val) ∨ (p.val = 3 ∧ q.val = 5 ∧ r.val = 9) := by
  intro p q r hp hpq hqr hall
  have h1 := List.all_eq_true.mp checkRem60AllB_eq_true p.val (List.mem_range.mpr p.isLt)
  rw [if_neg (by omega)] at h1
  have h2 := List.all_eq_true.mp h1 q.val (List.mem_range.mpr q.isLt)
  rw [if_neg (by omega)] at h2
  have h3 := List.all_eq_true.mp h2 r.val (List.mem_range.mpr r.isLt)
  rw [if_neg (by omega)] at h3
  have hrow : checkRem60RowEq p.val q.val r.val = true := by
    rw [checkRem60RowEq, List.all_eq_true]
    intro i hi
    have hlt : i < 16 := List.mem_range.mp hi
    have hi0 := hall ⟨i, hlt⟩
    simp only [rem60Vec] at hi0
    simp only [beq_iff_eq]
    omega
  rw [hrow] at h3
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h3
  rcases h3 with h | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, h3⟩

/-- Classification of `sin(π p / 30) + sin(π q / 30) = sin(π r / 30)` for `1 ≤ p ≤ q < r ≤ 15`. -/
lemma sin30_triples_classify {p q r : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (hqr : q < r) (hr : r ≤ 15)
    (hsum : Real.sin (Real.pi * (p : ℝ) / 30) + Real.sin (Real.pi * (q : ℝ) / 30) =
            Real.sin (Real.pi * (r : ℝ) / 30)) :
    (p + q = 10 ∧ r = 10 + p) ∨ (p = 3 ∧ q = 5 ∧ r = 9) := by
  have hsin_zeta : ∀ m : ℕ, m ≤ 30 →
      2 * Complex.I * (Real.sin (Real.pi * (m : ℝ) / 30) : ℂ) = zeta60 ^ m + zeta60 ^ (30 - m) := by
    intro m hm
    have hzm : zeta60 ^ m = Complex.exp ((Real.pi * (m : ℝ) / 30 : ℝ) * Complex.I) := by
      rw [zeta60, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hzneg : zeta60 ^ (30 - m) = -Complex.exp (-(Real.pi * (m : ℝ) / 30 : ℝ) * Complex.I) := by
      have hmul : zeta60 ^ (30 - m) * zeta60 ^ m = -1 := by
        rw [← pow_add, Nat.sub_add_cancel hm, zeta60_pow30]
      rw [hzm] at hmul
      have hne : Complex.exp ((Real.pi * (m : ℝ) / 30 : ℝ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      apply mul_right_cancel₀ hne
      rw [hmul, neg_mul, ← Complex.exp_add]
      have : -((Real.pi * (m : ℝ) / 30 : ℝ) : ℂ) * Complex.I + ((Real.pi * (m : ℝ) / 30 : ℝ) : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero]
    rw [hzm, hzneg, ← sub_eq_add_neg, Complex.ofReal_sin, Complex.sin]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (Complex.exp (-((Real.pi * (m : ℝ) / 30 : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((Real.pi * (m : ℝ) / 30 : ℝ) : ℂ) * Complex.I)) * hI2
  have hz0 : (zeta60 ^ p + zeta60 ^ (30 - p)) + (zeta60 ^ q + zeta60 ^ (30 - q)) -
      (zeta60 ^ r + zeta60 ^ (30 - r)) = 0 := by
    rw [← hsin_zeta p (by omega), ← hsin_zeta q (by omega), ← hsin_zeta r (by omega)]
    have hc : (Real.sin (Real.pi * (p : ℝ) / 30) : ℂ) + (Real.sin (Real.pi * (q : ℝ) / 30) : ℂ) -
        (Real.sin (Real.pi * (r : ℝ) / 30) : ℂ) = 0 := by exact_mod_cast (show _ = (0 : ℝ) by linarith)
    linear_combination 2 * Complex.I * hc
  rw [zeta60_pow_eq_rem60Vec (by omega : p ≤ 30), zeta60_pow_eq_rem60Vec (by omega : 30 - p ≤ 30),
      zeta60_pow_eq_rem60Vec (by omega : q ≤ 30), zeta60_pow_eq_rem60Vec (by omega : 30 - q ≤ 30),
      zeta60_pow_eq_rem60Vec (by omega : r ≤ 30), zeta60_pow_eq_rem60Vec (by omega : 30 - r ≤ 30)] at hz0
  have hsum_vec : ∑ i : Fin 16,
      ((rem60Vec p i + rem60Vec (30 - p) i + rem60Vec q i + rem60Vec (30 - q) i -
        rem60Vec r i - rem60Vec (30 - r) i : ℤ) : ℂ) * zeta60 ^ i.val = 0 := by
    simp only [Int.cast_sub, Int.cast_add, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linear_combination hz0
  have hall0 := zeta60_linIndep _ hsum_vec
  exact rem60_triples_decide ⟨p, by omega⟩ ⟨q, by omega⟩ ⟨r, by omega⟩ hp hpq hqr hall0

/-- Magnitude in `0..15` and sign in `{-1, 1}` of `sin(π k / 30)` for `k : ℤ`. -/
def absSin60 (k : ℤ) : ℕ :=
  let r := (k % 60).toNat
  let r' := if r < 30 then r else r - 30
  if r' ≤ 15 then r' else 30 - r'

def sgnSin60 (k : ℤ) : ℤ :=
  if (k % 60).toNat < 30 then 1 else -1

lemma sin_pi_div_30_eq_sgn_mul (k : ℤ) :
    Real.sin (Real.pi * (k : ℝ) / 30) =
      (sgnSin60 k : ℝ) * Real.sin (Real.pi * (absSin60 k : ℝ) / 30) := by
  set r := k % 60
  have hr0 : 0 ≤ r := Int.emod_nonneg k (by omega)
  have hr60 : r < 60 := Int.emod_lt_of_pos k (by omega)
  set rn := r.toNat
  have hrn : (rn : ℤ) = r := Int.toNat_of_nonneg hr0
  have hkr : Real.sin (Real.pi * (k : ℝ) / 30) = Real.sin (Real.pi * (rn : ℝ) / 30) := by
    have hdiv : k = 60 * (k / 60) + r := by have := Int.emod_add_mul_ediv k 60; linarith
    have hdivR : (k : ℝ) = 60 * ((k / 60 : ℤ) : ℝ) + (rn : ℝ) := by
      have : k = 60 * (k / 60) + (rn : ℤ) := by omega
      exact_mod_cast this
    rw [show Real.pi * (k : ℝ) / 30 = Real.pi * (rn : ℝ) / 30 + ((k / 60 : ℤ) : ℝ) * (2 * Real.pi) by
      rw [hdivR]; ring, Real.sin_add_int_mul_two_pi]
  rw [hkr]
  simp only [absSin60, sgnSin60]
  rw [show (k % 60).toNat = rn from rfl]
  by_cases h30 : rn < 30
  · simp only [h30, ↓reduceIte, Int.cast_one, one_mul]
    split_ifs with h15
    · rfl
    · rw [Nat.cast_sub (by omega : rn ≤ 30)]
      push_cast
      rw [show Real.pi * ((30 : ℝ) - (rn : ℝ)) / 30 = Real.pi - Real.pi * (rn : ℝ) / 30 by ring,
        Real.sin_pi_sub]
  · simp only [h30, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_one_mul]
    have hge : 30 ≤ rn := by omega
    have hlt60 : rn < 60 := by omega
    have hstep : Real.sin (Real.pi * (rn : ℝ) / 30) = -Real.sin (Real.pi * ((rn - 30 : ℕ) : ℝ) / 30) := by
      rw [Nat.cast_sub hge]
      push_cast
      rw [show Real.pi * ((rn : ℝ) - 30) / 30 = Real.pi * (rn : ℝ) / 30 - Real.pi by ring,
        Real.sin_sub_pi]; ring
    rw [hstep]
    split_ifs with h15
    · rfl
    · rw [Nat.cast_sub (by omega : rn - 30 ≤ 30)]
      push_cast
      rw [show Real.pi * ((30 : ℝ) - ((rn - 30 : ℕ) : ℝ)) / 30 = Real.pi - Real.pi * ((rn - 30 : ℕ) : ℝ) / 30 by ring,
        Real.sin_pi_sub]

/-- Explicit 48-element list of sporadic triples on the 60-grid. -/
def spor48List : List (ℕ × ℕ × ℕ) :=
  [(8, 39, 26), (8, 44, 27), (9, 38, 26), (9, 46, 28), (14, 38, 27), (14, 51, 32),
   (16, 39, 28), (16, 52, 33), (21, 44, 32), (21, 52, 34), (22, 46, 33), (22, 51, 34),
   (26, 8, 39), (26, 9, 38), (26, 32, 33), (26, 33, 32), (27, 8, 44), (27, 14, 38),
   (27, 28, 34), (27, 34, 28), (28, 9, 46), (28, 16, 39), (28, 27, 34), (28, 34, 27),
   (32, 14, 51), (32, 21, 44), (32, 26, 33), (32, 33, 26), (33, 16, 52), (33, 22, 46),
   (33, 26, 32), (33, 32, 26), (34, 21, 52), (34, 22, 51), (34, 27, 28), (34, 28, 27),
   (38, 26, 9), (38, 27, 14), (39, 26, 8), (39, 28, 16), (44, 27, 8), (44, 32, 21),
   (46, 28, 9), (46, 33, 22), (51, 32, 14), (51, 34, 22), (52, 33, 16), (52, 34, 21)]

lemma spor48List_length : spor48List.length = 48 := by decide
lemma spor48List_nodup : spor48List.Nodup := by decide

/-- Helper predicate: `(A, B, C)` has signed sine multiset `{(+3, +5, -9)}` or `{(-3, -5, +9)}`. -/
def isSpor359 (A B C : ℤ) : Bool :=
  let sa := sgnSin60 A * (absSin60 A : ℤ)
  let sb := sgnSin60 B * (absSin60 B : ℤ)
  let sc := sgnSin60 C * (absSin60 C : ℤ)
  (sa == 3 && sb == 5 && sc == -9) || (sa == 3 && sb == -9 && sc == 5) ||
  (sa == 5 && sb == 3 && sc == -9) || (sa == 5 && sb == -9 && sc == 3) ||
  (sa == -9 && sb == 3 && sc == 5) || (sa == -9 && sb == 5 && sc == 3) ||
  (sa == -3 && sb == -5 && sc == 9) || (sa == -3 && sb == 9 && sc == -5) ||
  (sa == -5 && sb == -3 && sc == 9) || (sa == -5 && sb == 9 && sc == -3) ||
  (sa == 9 && sb == -3 && sc == -5) || (sa == 9 && sb == -5 && sc == -3)

/-- Fast pure-`Nat` boolean mirror of `offsideCross 60 k0 k1` for `k0, k1 < 60`. -/
private def offsideCross60B (k0 k1 : ℕ) : Bool :=
  k0 != 25 && k0 != 35 && k1 != 25 && k1 != 35 &&
  let A := (12 * k0 + 420) % 720
  let B := (12 * k1 + 660) % 720
  let D := (240 + 12 * k1 + 720 - 12 * k0) % 720
  ((0 < A && A < 360 && 0 < B && B < 360 && 0 < D && D < 360) ||
   (360 < A && A < 720 && 360 < B && B < 720 && 360 < D && D < 720))

private lemma offsideCross60B_iff {k0 k1 : ℕ} (hk0 : k0 < 60) (hk1 : k1 < 60) :
    offsideCross60B k0 k1 = true ↔ offsideCross 60 k0 k1 := by
  unfold offsideCross60B offsideCross
  have hA : (((12 * k0 + 420) % 720 : ℕ) : ℤ) = (12 * (k0 : ℤ) - 5 * 60) % (12 * 60) := by
    have : 12 * (k0 : ℤ) - 5 * 60 = (12 * (k0 : ℤ) + 420) + (-1) * 720 := by ring
    rw [show (12 * (60 : ℤ)) = 720 by norm_num, this, Int.add_mul_emod_self_right]; norm_cast
  have hB : (((12 * k1 + 660) % 720 : ℕ) : ℤ) = (12 * (k1 : ℤ) - 60) % (12 * 60) := by
    have : 12 * (k1 : ℤ) - 60 = (12 * (k1 : ℤ) + 660) + (-1) * 720 := by ring
    rw [show (12 * (60 : ℤ)) = 720 by norm_num, this, Int.add_mul_emod_self_right]; norm_cast
  have hD : (((240 + 12 * k1 + 720 - 12 * k0) % 720 : ℕ) : ℤ) = (4 * 60 + 12 * ((k1 : ℤ) - k0)) % (12 * 60) := by
    have hle : 12 * k0 ≤ 240 + 12 * k1 + 720 := by omega
    have : 4 * (60 : ℤ) + 12 * ((k1 : ℤ) - k0) = ((240 + 12 * k1 + 720 - 12 * k0 : ℕ) : ℤ) + (-1) * 720 := by omega
    rw [show (12 * (60 : ℤ)) = 720 by norm_num, this, Int.add_mul_emod_self_right]; norm_cast
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]
  norm_num only at hA hB hD ⊢
  rw [← hA, ← hB, ← hD]
  omega

/-- Every element of `spor48List` is in `0..59`, satisfies `offsideCross 60`, has `gcd = 1`, and is a `(3,5,9)` sine triple! -/
private def spor48SoundB : Bool :=
  spor48List.all fun t =>
    t.1 < 60 && t.2.1 < 60 && t.2.2 < 60 &&
    offsideCross60B t.1 t.2.1 && offsideCross60B t.2.1 t.2.2 && offsideCross60B t.2.2 t.1 &&
    Nat.gcd (Nat.gcd t.1 t.2.1) (Nat.gcd t.2.2 60) == 1 &&
    isSpor359 ((t.1 : ℤ) + t.2.1 - t.2.2) ((t.1 : ℤ) - t.2.1 + t.2.2) (-(t.1 : ℤ) + t.2.1 + t.2.2)

private lemma spor48SoundB_eq_true : spor48SoundB = true := by decide

lemma spor48List_sound :
    ∀ t ∈ spor48List,
      t.1 < 60 ∧ t.2.1 < 60 ∧ t.2.2 < 60 ∧
      offsideCross 60 t.1 t.2.1 ∧ offsideCross 60 t.2.1 t.2.2 ∧ offsideCross 60 t.2.2 t.1 ∧
      Nat.gcd (Nat.gcd t.1 t.2.1) (Nat.gcd t.2.2 60) = 1 ∧
      isSpor359 ((t.1 : ℤ) + t.2.1 - t.2.2) ((t.1 : ℤ) - t.2.1 + t.2.2) (-(t.1 : ℤ) + t.2.1 + t.2.2) = true := by
  intro t ht
  have h := List.all_eq_true.mp spor48SoundB_eq_true t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h01⟩, h12⟩, h20⟩, hgcd⟩, hsp⟩
  exact ⟨h1, h2, h3, (offsideCross60B_iff h1 h2).mp h01, (offsideCross60B_iff h2 h3).mp h12,
    (offsideCross60B_iff h3 h1).mp h20, hgcd, hsp⟩

/-- Any `(3,5,9)` sine triple has vanishing real sine sum. -/
lemma sin_sum_zero_of_isSpor359 {A B C : ℤ} (h : isSpor359 A B C = true) :
    Real.sin (Real.pi * (A : ℝ) / 30) + Real.sin (Real.pi * (B : ℝ) / 30) +
    Real.sin (Real.pi * (C : ℝ) / 30) = 0 := by
  rw [sin_pi_div_30_eq_sgn_mul A, sin_pi_div_30_eq_sgn_mul B, sin_pi_div_30_eq_sgn_mul C]
  have hid := sin_pi_div_ten_add_sin_pi_div_six
  have hs3 : Real.sin (Real.pi * (3 : ℕ) / 30) = Real.sin (Real.pi / 10) := by congr 1; push_cast; ring
  have hs5 : Real.sin (Real.pi * (5 : ℕ) / 30) = Real.sin (Real.pi / 6) := by congr 1; push_cast; ring
  have hs9 : Real.sin (Real.pi * (9 : ℕ) / 30) = Real.sin (3 * Real.pi / 10) := by congr 1; push_cast; ring
  have hval : ∀ x : ℤ,
      (sgnSin60 x * (absSin60 x : ℤ) = 3 → (sgnSin60 x : ℝ) * Real.sin (Real.pi * (absSin60 x : ℝ) / 30) = Real.sin (Real.pi / 10)) ∧
      (sgnSin60 x * (absSin60 x : ℤ) = -3 → (sgnSin60 x : ℝ) * Real.sin (Real.pi * (absSin60 x : ℝ) / 30) = -Real.sin (Real.pi / 10)) ∧
      (sgnSin60 x * (absSin60 x : ℤ) = 5 → (sgnSin60 x : ℝ) * Real.sin (Real.pi * (absSin60 x : ℝ) / 30) = Real.sin (Real.pi / 6)) ∧
      (sgnSin60 x * (absSin60 x : ℤ) = -5 → (sgnSin60 x : ℝ) * Real.sin (Real.pi * (absSin60 x : ℝ) / 30) = -Real.sin (Real.pi / 6)) ∧
      (sgnSin60 x * (absSin60 x : ℤ) = 9 → (sgnSin60 x : ℝ) * Real.sin (Real.pi * (absSin60 x : ℝ) / 30) = Real.sin (3 * Real.pi / 10)) ∧
      (sgnSin60 x * (absSin60 x : ℤ) = -9 → (sgnSin60 x : ℝ) * Real.sin (Real.pi * (absSin60 x : ℝ) / 30) = -Real.sin (3 * Real.pi / 10)) := by
    intro x
    have hsg : sgnSin60 x = 1 ∨ sgnSin60 x = -1 := by unfold sgnSin60; split_ifs <;> simp
    rcases hsg with hs | hs <;> simp only [hs, one_mul, neg_one_mul, Int.cast_one, Int.cast_neg] <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;>
      (try omega) <;>
      (have ha : absSin60 x = 3 ∨ absSin60 x = 5 ∨ absSin60 x = 9 := by omega)
    · rw [show absSin60 x = 3 by omega]; simpa using hs3
    · rw [show absSin60 x = 5 by omega]; simpa using hs5
    · rw [show absSin60 x = 9 by omega]; simpa using hs9
    · rw [show absSin60 x = 3 by omega]; push_cast at hs3 ⊢; rw [hs3]
    · rw [show absSin60 x = 5 by omega]; push_cast at hs5 ⊢; rw [hs5]
    · rw [show absSin60 x = 9 by omega]; push_cast at hs9 ⊢; rw [hs9]
  unfold isSpor359 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (((((((((((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) |
    ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)
  · rw [(hval A).1 h1, (hval B).2.2.1 h2, (hval C).2.2.2.2.2 h3]; linarith
  · rw [(hval A).1 h1, (hval B).2.2.2.2.2 h2, (hval C).2.2.1 h3]; linarith
  · rw [(hval A).2.2.1 h1, (hval B).1 h2, (hval C).2.2.2.2.2 h3]; linarith
  · rw [(hval A).2.2.1 h1, (hval B).2.2.2.2.2 h2, (hval C).1 h3]; linarith
  · rw [(hval A).2.2.2.2.2 h1, (hval B).1 h2, (hval C).2.2.1 h3]; linarith
  · rw [(hval A).2.2.2.2.2 h1, (hval B).2.2.1 h2, (hval C).1 h3]; linarith
  · rw [(hval A).2.1 h1, (hval B).2.2.2.1 h2, (hval C).2.2.2.2.1 h3]; linarith
  · rw [(hval A).2.1 h1, (hval B).2.2.2.2.1 h2, (hval C).2.2.2.1 h3]; linarith
  · rw [(hval A).2.2.2.1 h1, (hval B).2.1 h2, (hval C).2.2.2.2.1 h3]; linarith
  · rw [(hval A).2.2.2.1 h1, (hval B).2.2.2.2.1 h2, (hval C).2.1 h3]; linarith
  · rw [(hval A).2.2.2.2.1 h1, (hval B).2.1 h2, (hval C).2.2.2.1 h3]; linarith
  · rw [(hval A).2.2.2.2.1 h1, (hval B).2.2.2.1 h2, (hval C).2.1 h3]; linarith

/-- Fast pure-`Nat` boolean check of completeness of `spor48List` over all `(3, 5, 9)` triples! -/
private def spor12Vals : List ℕ := [3, 5, 9, 21, 25, 27, 33, 35, 39, 51, 55, 57]

private def sporPatterns : List (List ℕ × List ℕ × List ℕ) :=
  [([3, 27], [5, 25], [39, 51]), ([3, 27], [39, 51], [5, 25]),
   ([5, 25], [3, 27], [39, 51]), ([5, 25], [39, 51], [3, 27]),
   ([39, 51], [3, 27], [5, 25]), ([39, 51], [5, 25], [3, 27]),
   ([33, 57], [35, 55], [9, 21]), ([33, 57], [9, 21], [35, 55]),
   ([35, 55], [33, 57], [9, 21]), ([35, 55], [9, 21], [33, 57]),
   ([9, 21], [33, 57], [35, 55]), ([9, 21], [35, 55], [33, 57])]

private def checkSpor48CompleteB : Bool :=
  sporPatterns.all fun pat =>
    pat.1.all fun a =>
    pat.2.1.all fun b =>
    pat.2.2.all fun c =>
    [false, true].all fun f0 =>
    [false, true].all fun f1 =>
      let k0 := ((a + b) / 2 % 30) + if f0 then 30 else 0
      let k1 := ((a + c) / 2 % 30) + if f1 then 30 else 0
      let k2 := (k0 + k1 + 60 - a) % 60
      !(offsideCross60B k0 k1 && offsideCross60B k1 k2 && offsideCross60B k2 k0) ||
      spor48List.elem (k0, k1, k2)

private lemma checkSpor48CompleteB_eq_true : checkSpor48CompleteB = true := by decide

private lemma spor48_complete_decide :
    ∀ (a : ℕ), a < 60 → ∀ (b : ℕ), b < 60 → ∀ (c : ℕ), c < 60 →
      isSpor359 a b c = true →
      ∀ f0 : Bool, ∀ f1 : Bool,
        let k0 := ((a + b) / 2 % 30) + if f0 then 30 else 0
        let k1 := ((a + c) / 2 % 30) + if f1 then 30 else 0
        let k2 := ((k0 + k1 + 60 - a) % 60)
        (offsideCross 60 k0 k1 ∧ offsideCross 60 k1 k2 ∧ offsideCross 60 k2 k0) →
        (k0, k1, k2) ∈ spor48List := by
  intro a ha b hb c hc hsp f0 f1 k0 k1 k2 ⟨h01, h12, h20⟩
  have hk0 : k0 < 60 := by dsimp [k0]; split_ifs <;> omega
  have hk1 : k1 < 60 := by dsimp [k1]; split_ifs <;> omega
  have hk2 : k2 < 60 := by dsimp [k2]; omega
  have hpat : ∃ pat ∈ sporPatterns, a ∈ pat.1 ∧ b ∈ pat.2.1 ∧ c ∈ pat.2.2 := by
    have hmap : ∀ x : Fin 60,
        (sgnSin60 x.val * (absSin60 x.val : ℤ) = 3 → x.val ∈ ([3, 27] : List ℕ)) ∧
        (sgnSin60 x.val * (absSin60 x.val : ℤ) = -3 → x.val ∈ ([33, 57] : List ℕ)) ∧
        (sgnSin60 x.val * (absSin60 x.val : ℤ) = 5 → x.val ∈ ([5, 25] : List ℕ)) ∧
        (sgnSin60 x.val * (absSin60 x.val : ℤ) = -5 → x.val ∈ ([35, 55] : List ℕ)) ∧
        (sgnSin60 x.val * (absSin60 x.val : ℤ) = 9 → x.val ∈ ([9, 21] : List ℕ)) ∧
        (sgnSin60 x.val * (absSin60 x.val : ℤ) = -9 → x.val ∈ ([39, 51] : List ℕ)) := by decide
    unfold isSpor359 at hsp
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp
    rcases hsp with (((((((((((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) |
      ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)
    · exact ⟨([3, 27], [5, 25], [39, 51]), by decide, (hmap ⟨a, ha⟩).1 h1, (hmap ⟨b, hb⟩).2.2.1 h2, (hmap ⟨c, hc⟩).2.2.2.2.2 h3⟩
    · exact ⟨([3, 27], [39, 51], [5, 25]), by decide, (hmap ⟨a, ha⟩).1 h1, (hmap ⟨b, hb⟩).2.2.2.2.2 h2, (hmap ⟨c, hc⟩).2.2.1 h3⟩
    · exact ⟨([5, 25], [3, 27], [39, 51]), by decide, (hmap ⟨a, ha⟩).2.2.1 h1, (hmap ⟨b, hb⟩).1 h2, (hmap ⟨c, hc⟩).2.2.2.2.2 h3⟩
    · exact ⟨([5, 25], [39, 51], [3, 27]), by decide, (hmap ⟨a, ha⟩).2.2.1 h1, (hmap ⟨b, hb⟩).2.2.2.2.2 h2, (hmap ⟨c, hc⟩).1 h3⟩
    · exact ⟨([39, 51], [3, 27], [5, 25]), by decide, (hmap ⟨a, ha⟩).2.2.2.2.2 h1, (hmap ⟨b, hb⟩).1 h2, (hmap ⟨c, hc⟩).2.2.1 h3⟩
    · exact ⟨([39, 51], [5, 25], [3, 27]), by decide, (hmap ⟨a, ha⟩).2.2.2.2.2 h1, (hmap ⟨b, hb⟩).2.2.1 h2, (hmap ⟨c, hc⟩).1 h3⟩
    · exact ⟨([33, 57], [35, 55], [9, 21]), by decide, (hmap ⟨a, ha⟩).2.1 h1, (hmap ⟨b, hb⟩).2.2.2.1 h2, (hmap ⟨c, hc⟩).2.2.2.2.1 h3⟩
    · exact ⟨([33, 57], [9, 21], [35, 55]), by decide, (hmap ⟨a, ha⟩).2.1 h1, (hmap ⟨b, hb⟩).2.2.2.2.1 h2, (hmap ⟨c, hc⟩).2.2.2.1 h3⟩
    · exact ⟨([35, 55], [33, 57], [9, 21]), by decide, (hmap ⟨a, ha⟩).2.2.2.1 h1, (hmap ⟨b, hb⟩).2.1 h2, (hmap ⟨c, hc⟩).2.2.2.2.1 h3⟩
    · exact ⟨([35, 55], [9, 21], [33, 57]), by decide, (hmap ⟨a, ha⟩).2.2.2.1 h1, (hmap ⟨b, hb⟩).2.2.2.2.1 h2, (hmap ⟨c, hc⟩).2.1 h3⟩
    · exact ⟨([9, 21], [33, 57], [35, 55]), by decide, (hmap ⟨a, ha⟩).2.2.2.2.1 h1, (hmap ⟨b, hb⟩).2.1 h2, (hmap ⟨c, hc⟩).2.2.2.1 h3⟩
    · exact ⟨([9, 21], [35, 55], [33, 57]), by decide, (hmap ⟨a, ha⟩).2.2.2.2.1 h1, (hmap ⟨b, hb⟩).2.2.2.1 h2, (hmap ⟨c, hc⟩).2.1 h3⟩
  rcases hpat with ⟨pat, hpm, hap, hbp, hcp⟩
  have h1 := List.all_eq_true.mp checkSpor48CompleteB_eq_true pat hpm
  have h2 := List.all_eq_true.mp h1 a hap
  have h3 := List.all_eq_true.mp h2 b hbp
  have h4 := List.all_eq_true.mp h3 c hcp
  have h5 := List.all_eq_true.mp h4 f0 (by cases f0 <;> simp)
  have h6 := List.all_eq_true.mp h5 f1 (by cases f1 <;> simp)
  have hb01 := (offsideCross60B_iff hk0 hk1).mpr h01
  have hb12 := (offsideCross60B_iff hk1 hk2).mpr h12
  have hb20 := (offsideCross60B_iff hk2 hk0).mpr h20
  change (!(offsideCross60B k0 k1 && offsideCross60B k1 k2 && offsideCross60B k2 k0) ||
    spor48List.elem (k0, k1, k2)) = true at h6
  rw [hb01, hb12, hb20] at h6
  simpa [List.elem_eq_mem] using h6

lemma spor48_mem_of_isSpor359 {k0 k1 k2 : ℕ} (hk0 : k0 < 60) (hk1 : k1 < 60) (hk2 : k2 < 60)
    (h01 : offsideCross 60 k0 k1) (h12 : offsideCross 60 k1 k2) (h20 : offsideCross 60 k2 k0)
    (hsp : isSpor359 ((k0 : ℤ) + k1 - k2) ((k0 : ℤ) - k1 + k2) (-(k0 : ℤ) + k1 + k2) = true) :
    (k0, k1, k2) ∈ spor48List := by
  obtain ⟨a, ha_eq⟩ : ∃ a, a = (((k0 : ℤ) + k1 - k2) % 60).toNat := ⟨_, rfl⟩
  obtain ⟨b, hb_eq⟩ : ∃ b, b = (((k0 : ℤ) - k1 + k2) % 60).toNat := ⟨_, rfl⟩
  obtain ⟨c, hc_eq⟩ : ∃ c, c = ((-(k0 : ℤ) + k1 + k2) % 60).toNat := ⟨_, rfl⟩
  have ha_mod : (a : ℤ) = ((k0 : ℤ) + k1 - k2) % 60 := by
    rw [ha_eq]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hb_mod : (b : ℤ) = ((k0 : ℤ) - k1 + k2) % 60 := by
    rw [hb_eq]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hc_mod : (c : ℤ) = (-(k0 : ℤ) + k1 + k2) % 60 := by
    rw [hc_eq]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  clear ha_eq hb_eq hc_eq
  have ha60 : a < 60 := by have := Int.emod_lt_of_pos ((k0 : ℤ) + k1 - k2) (by omega : (0 : ℤ) < 60); omega
  have hb60 : b < 60 := by have := Int.emod_lt_of_pos ((k0 : ℤ) - k1 + k2) (by omega : (0 : ℤ) < 60); omega
  have hc60 : c < 60 := by have := Int.emod_lt_of_pos (-(k0 : ℤ) + k1 + k2) (by omega : (0 : ℤ) < 60); omega
  have hsp' : isSpor359 a b c = true := by
    have habs : ∀ x : ℤ, absSin60 (x % 60) = absSin60 x := fun x => by simp [absSin60]
    have hsgn : ∀ x : ℤ, sgnSin60 (x % 60) = sgnSin60 x := fun x => by simp [sgnSin60]
    simpa only [isSpor359, ha_mod, hb_mod, hc_mod, habs, hsgn] using hsp
  have hmem12 : ∀ x : ℕ, x < 60 → (absSin60 x = 3 ∨ absSin60 x = 5 ∨ absSin60 x = 9) → x ∈ spor12Vals := by
    intro x hx h
    have hdec : ∀ y : Fin 60, (absSin60 y.val = 3 ∨ absSin60 y.val = 5 ∨ absSin60 y.val = 9) → y.val ∈ spor12Vals := by decide
    exact hdec ⟨x, hx⟩ h
  have habs_val : ∀ x : ℤ, (sgnSin60 x * (absSin60 x : ℤ) = 3 ∨ sgnSin60 x * (absSin60 x : ℤ) = -3 ∨
      sgnSin60 x * (absSin60 x : ℤ) = 5 ∨ sgnSin60 x * (absSin60 x : ℤ) = -5 ∨
      sgnSin60 x * (absSin60 x : ℤ) = 9 ∨ sgnSin60 x * (absSin60 x : ℤ) = -9) →
      absSin60 x = 3 ∨ absSin60 x = 5 ∨ absSin60 x = 9 := by
    intro x hx
    have hsg : sgnSin60 x = 1 ∨ sgnSin60 x = -1 := by unfold sgnSin60; split_ifs <;> simp
    rcases hsg with hs | hs <;> rw [hs] at hx <;> omega
  have hmem_abc : a ∈ spor12Vals ∧ b ∈ spor12Vals ∧ c ∈ spor12Vals := by
    unfold isSpor359 at hsp'
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp'
    refine ⟨hmem12 a ha60 (habs_val a ?_), hmem12 b hb60 (habs_val b ?_), hmem12 c hc60 (habs_val c ?_)⟩ <;>
      (rcases hsp' with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> simp [h])
  have ha_odd : a % 2 = 1 := by
    have : ∀ x ∈ spor12Vals, x % 2 = 1 := by decide
    exact this a hmem_abc.1
  have hb_odd : b % 2 = 1 := by
    have : ∀ x ∈ spor12Vals, x % 2 = 1 := by decide
    exact this b hmem_abc.2.1
  have hc_odd : c % 2 = 1 := by
    have : ∀ x ∈ spor12Vals, x % 2 = 1 := by decide
    exact this c hmem_abc.2.2
  have hk0_eq : k0 = ((a + b) / 2 % 30) + if decide (30 ≤ k0) then 30 else 0 := by
    clear h01 h12 h20 hsp hsp' hmem_abc hmem12 habs_val
    have hmod : (2 * (k0 : ℤ)) % 60 = ((a : ℤ) + (b : ℤ)) % 60 := by
      rw [ha_mod, hb_mod, ← Int.add_emod]; congr 1; ring
    obtain ⟨s0, hs0⟩ : ∃ s0, s0 = (a + b) / 2 := ⟨_, rfl⟩
    have hab : (a : ℤ) + (b : ℤ) = 2 * (s0 : ℤ) := by omega
    rw [hab, show (60 : ℤ) = 2 * 30 by norm_num, Int.mul_emod_mul_of_pos _ _ (by norm_num : (0 : ℤ) < 2),
        Int.mul_emod_mul_of_pos _ _ (by norm_num : (0 : ℤ) < 2)] at hmod
    have h30m : (k0 : ℤ) % 30 = (s0 : ℤ) % 30 := by omega
    rw [← hs0]
    by_cases h30 : 30 ≤ k0 <;> simp [h30] <;> omega
  have hk1_eq : k1 = ((a + c) / 2 % 30) + if decide (30 ≤ k1) then 30 else 0 := by
    clear h01 h12 h20 hsp hsp' hmem_abc hmem12 habs_val hk0_eq
    have hmod : (2 * (k1 : ℤ)) % 60 = ((a : ℤ) + (c : ℤ)) % 60 := by
      rw [ha_mod, hc_mod, ← Int.add_emod]; congr 1; ring
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = (a + c) / 2 := ⟨_, rfl⟩
    have hac : (a : ℤ) + (c : ℤ) = 2 * (s1 : ℤ) := by omega
    rw [hac, show (60 : ℤ) = 2 * 30 by norm_num, Int.mul_emod_mul_of_pos _ _ (by norm_num : (0 : ℤ) < 2),
        Int.mul_emod_mul_of_pos _ _ (by norm_num : (0 : ℤ) < 2)] at hmod
    have h30m : (k1 : ℤ) % 30 = (s1 : ℤ) % 30 := by omega
    rw [← hs1]
    by_cases h30 : 30 ≤ k1 <;> simp [h30] <;> omega
  have hk2_eq : k2 = (k0 + k1 + 60 - a) % 60 := by
    clear h01 h12 h20 hsp hsp' hmem_abc hmem12 habs_val hk0_eq hk1_eq
    have hmod : (k2 : ℤ) % 60 = ((k0 : ℤ) + k1 + 60 - a) % 60 := by
      rw [ha_mod]
      have : ((k0 : ℤ) + k1 - k2) % 60 = ((k0 : ℤ) + k1 - k2) - 60 * (((k0 : ℤ) + k1 - k2) / 60) := by
        have := Int.emod_add_mul_ediv ((k0 : ℤ) + k1 - k2) 60; linarith
      rw [this]
      have h1 : (k0 : ℤ) + k1 + 60 - ((k0 : ℤ) + k1 - k2 - 60 * (((k0 : ℤ) + k1 - k2) / 60)) =
          (k2 : ℤ) + (1 + (((k0 : ℤ) + k1 - k2) / 60)) * 60 := by ring
      rw [h1, Int.add_mul_emod_self_right]
    omega
  have hres := spor48_complete_decide a ha60 b hb60 c hc60 hsp' (decide (30 ≤ k0)) (decide (30 ≤ k1))
  dsimp only at hres
  rw [← hk0_eq, ← hk1_eq] at hres
  rw [← hk2_eq] at hres
  exact hres ⟨h01, h12, h20⟩


end A338123Spor

namespace A338123Fams
open A338123Geom A338123P01 A338123Spor

/-! ### Part 3C-1: Family sets, exact interval counts, and pairwise overlaps -/

def offTriple (n j0 j1 j2 : ℕ) : Prop :=
  offsideCross n j0 j1 ∧ offsideCross n j1 j2 ∧ offsideCross n j2 j0

instance (n j0 j1 j2 : ℕ) : Decidable (offTriple n j0 j1 j2) := by
  unfold offTriple; infer_instance

def isFam1a0 (n j0 j1 j2 : ℕ) : Prop := (2 * j2) % n = 0 ∧ (2 * (j0 + j1)) % n = 0
def isFam1a (n j0 j1 j2 : ℕ) : Prop :=
  isFam1a0 n j0 j1 j2 ∨ isFam1a0 n j1 j2 j0 ∨ isFam1a0 n j2 j0 j1

def isFam1b0 (n j0 j1 j2 : ℕ) : Prop :=
  (2 * ((j0 : ℤ) + j1 - j2)) % (n : ℤ) = 0 ∧ (4 * ((j0 : ℤ) - j1)) % (2 * (n : ℤ)) = (n : ℤ)
def isFam1b (n j0 j1 j2 : ℕ) : Prop :=
  isFam1b0 n j0 j1 j2 ∨ isFam1b0 n j1 j2 j0 ∨ isFam1b0 n j2 j0 j1

def isFam2 (n j0 j1 j2 : ℕ) : Prop :=
  ((6 * ((j2 : ℤ) - j1)) % (3 * (n : ℤ)) = (n : ℤ) ∧ (6 * ((j2 : ℤ) - j0)) % (3 * (n : ℤ)) = 2 * (n : ℤ)) ∨
  ((6 * ((j2 : ℤ) - j1)) % (3 * (n : ℤ)) = 2 * (n : ℤ) ∧ (6 * ((j2 : ℤ) - j0)) % (3 * (n : ℤ)) = (n : ℤ))

def isSpor (n j0 j1 j2 : ℕ) : Prop :=
  ∃ t ∈ spor48List, 60 * j0 = t.1 * n ∧ 60 * j1 = t.2.1 * n ∧ 60 * j2 = t.2.2 * n

instance (n j0 j1 j2 : ℕ) : Decidable (isFam1a0 n j0 j1 j2) := by unfold isFam1a0; infer_instance
instance (n j0 j1 j2 : ℕ) : Decidable (isFam1a n j0 j1 j2) := by unfold isFam1a; infer_instance
instance (n j0 j1 j2 : ℕ) : Decidable (isFam1b0 n j0 j1 j2) := by unfold isFam1b0; infer_instance
instance (n j0 j1 j2 : ℕ) : Decidable (isFam1b n j0 j1 j2) := by unfold isFam1b; infer_instance
instance (n j0 j1 j2 : ℕ) : Decidable (isFam2 n j0 j1 j2) := by unfold isFam2; infer_instance
instance (n j0 j1 j2 : ℕ) : Decidable (isSpor n j0 j1 j2) := by unfold isSpor; infer_instance

def Fam1a0Set (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t => offTriple n t.1.val t.2.1.val t.2.2.val ∧ isFam1a0 n t.1.val t.2.1.val t.2.2.val
def Fam1aSet (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t => offTriple n t.1.val t.2.1.val t.2.2.val ∧ isFam1a n t.1.val t.2.1.val t.2.2.val
def Fam1b0Set (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t => offTriple n t.1.val t.2.1.val t.2.2.val ∧ isFam1b0 n t.1.val t.2.1.val t.2.2.val
def Fam1bSet (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t => offTriple n t.1.val t.2.1.val t.2.2.val ∧ isFam1b n t.1.val t.2.1.val t.2.2.val
def Fam2Set (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t => offTriple n t.1.val t.2.1.val t.2.2.val ∧ isFam2 n t.1.val t.2.1.val t.2.2.val
def SporSet (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t => offTriple n t.1.val t.2.1.val t.2.2.val ∧ isSpor n t.1.val t.2.1.val t.2.2.val

def cycT {n : ℕ} (t : Fin n × Fin n × Fin n) : Fin n × Fin n × Fin n := (t.2.1, t.2.2, t.1)

lemma cycT_inj {n : ℕ} : Function.Injective (@cycT n) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simp [cycT] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl

/-- Universal interval counting lemma for `{j : Fin n | L * n < 12 * j.val < R * n}`. -/
lemma card_filter_Ioo12 {n L R : ℕ} (hn : 0 < n) (hLR : L < R) (hR : R ≤ 12) :
    ((Finset.univ : Finset (Fin n)).filter (fun j => L * n < 12 * j.val ∧ 12 * j.val < R * n)).card =
      (R * n + 11) / 12 - (L * n) / 12 - 1 := by
  have hbij : ((Finset.univ : Finset (Fin n)).filter (fun j => L * n < 12 * j.val ∧ 12 * j.val < R * n)).card =
      (Finset.Ico ((L * n) / 12 + 1) ((R * n + 11) / 12)).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj; have := (Finset.mem_filter.mp hj).2; exact Finset.mem_Ico.mpr (by omega)
    · intro a _ b _ h; exact Fin.ext h
    · intro m hm; have := Finset.mem_Ico.mp hm
      have hmn : m < n := by
        have : 12 * m < R * n := by omega
        have : R * n ≤ 12 * n := Nat.mul_le_mul_right n hR
        omega
      exact ⟨⟨m, hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
  rw [hbij, Nat.card_Ico]; omega

/-- Removing one point `12 * j = K * n` from an `Ioo12` interval. -/
lemma card_filter_Ioo12_ne {n L R K : ℕ} (hn : 0 < n) (hLK : L < K) (hKR : K < R) (hR : R ≤ 12) :
    ((Finset.univ : Finset (Fin n)).filter
        (fun j => L * n < 12 * j.val ∧ 12 * j.val < R * n ∧ 12 * j.val ≠ K * n)).card =
      ((R * n + 11) / 12 - (L * n) / 12 - 1) - (if 12 ∣ K * n then 1 else 0) := by
  set S := (Finset.univ : Finset (Fin n)).filter (fun j => L * n < 12 * j.val ∧ 12 * j.val < R * n)
  set T := (Finset.univ : Finset (Fin n)).filter (fun j => L * n < 12 * j.val ∧ 12 * j.val < R * n ∧ 12 * j.val ≠ K * n)
  have hS : S.card = (R * n + 11) / 12 - (L * n) / 12 - 1 := card_filter_Ioo12 hn (by omega) hR
  split_ifs with hdvd
  · have hlt : (K * n) / 12 < n := by
      have : K * n < 12 * n := Nat.mul_lt_mul_of_pos_right (by omega) hn
      omega
    let x0 : Fin n := ⟨(K * n) / 12, hlt⟩
    have hx0 : 12 * x0.val = K * n := by dsimp [x0]; omega
    have hxS : x0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h1 : L * n < K * n := Nat.mul_lt_mul_of_pos_right hLK hn
      have h2 : K * n < R * n := Nat.mul_lt_mul_of_pos_right hKR hn
      omega⟩
    have hTeq : T = S.erase x0 := by
      ext j; simp only [T, S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      constructor
      · rintro ⟨h1, h2, hne⟩; exact ⟨by omega, h1, h2⟩
      · rintro ⟨hne, h1, h2⟩; exact ⟨h1, h2, by omega⟩
    rw [hTeq, Finset.card_erase_of_mem hxS, hS]
  · have hTeq : T = S := by
      ext j; simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun heq => hdvd ⟨j.val, by omega⟩⟩⟩
    rw [hTeq, hS]; omega

/-- Helper: `offTriple` implies the exact 1-parameter characterization of `Fam1a0`. -/
lemma mem_Fam1a0_iff {n : ℕ} (hn : 3 ≤ n) (t : Fin n × Fin n × Fin n) :
    t ∈ Fam1a0Set n ↔
      (t.2.2.val = 0 ∧ t.1.val + t.2.1.val = n ∧ 7 * n < 12 * t.1.val ∧ 12 * t.1.val < 8 * n) ∨
      (2 ∣ n ∧ 2 * t.2.2.val = n ∧ t.1.val + t.2.1.val = n ∧
        2 * n < 12 * t.1.val ∧ 12 * t.1.val < 7 * n ∧ 12 * t.1.val ≠ 5 * n) := by
  have hn0 : 0 < n := by omega
  rcases t with ⟨j0, j1, j2⟩
  rw [Fam1a0Set, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, offTriple, isFam1a0]
  have hj0 := j0.isLt; have hj1 := j1.isLt; have hj2 := j2.isLt
  rw [offsideCross_iff_regions hn0 hj0 hj1, offsideCross_iff_regions hn0 hj1 hj2, offsideCross_iff_regions hn0 hj2 hj0]
  dsimp only
  constructor
  · rintro ⟨⟨h01, h12, h20⟩, h2z, h01z⟩
    have hj2_cases : j2.val = 0 ∨ (2 ∣ n ∧ 2 * j2.val = n) := by
      obtain ⟨d, hd⟩ : ∃ d : ℕ, d = (2 * j2.val) / n := ⟨_, rfl⟩
      have hq : 2 * j2.val = n * d := by
        have := Nat.div_add_mod (2 * j2.val) n; rw [h2z, ← hd] at this; linarith
      have hlt : d < 2 := by rw [hd]; exact Nat.div_lt_of_lt_mul (by omega)
      have : d = 0 ∨ d = 1 := by omega
      rcases this with rfl | rfl
      · left; omega
      · right; exact ⟨⟨j2.val, by omega⟩, by omega⟩
    have hsum_cases : j0.val + j1.val = 0 ∨ 2 * (j0.val + j1.val) = n ∨
        j0.val + j1.val = n ∨ 2 * (j0.val + j1.val) = 3 * n := by
      obtain ⟨d, hd⟩ : ∃ d : ℕ, d = (2 * (j0.val + j1.val)) / n := ⟨_, rfl⟩
      have hq : 2 * (j0.val + j1.val) = n * d := by
        have := Nat.div_add_mod (2 * (j0.val + j1.val)) n; rw [h01z, ← hd] at this; linarith
      have hlt : d < 4 := by rw [hd]; exact Nat.div_lt_of_lt_mul (by omega)
      have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> omega
    rcases hj2_cases with h20' | ⟨h2d, h2h⟩
    · left
      rw [h20'] at h12 h20
      rcases hsum_cases with hs | hs | hs | hs <;>
        (rcases h01 with h01 | h01 <;> rcases h12 with h12 | h12 <;> rcases h20 with h20 | h20 <;>
          (try dsimp only at h01 h12 h20) <;> (try split_ifs at h01) <;> (try split_ifs at h12) <;> (try split_ifs at h20) <;> omega)
    · right
      rcases hsum_cases with hs | hs | hs | hs <;>
        (rcases h01 with h01 | h01 <;> rcases h12 with h12 | h12 <;> rcases h20 with h20 | h20 <;>
          (try dsimp only at h01 h12 h20) <;> (try split_ifs at h01) <;> (try split_ifs at h12) <;> (try split_ifs at h20) <;> omega)
  · rintro (⟨h20', hsum, h7, h8⟩ | ⟨h2d, h2h, hsum, h2, h7, hne5⟩)
    · refine ⟨⟨?_, ?_, ?_⟩, by rw [h20']; simp, by rw [hsum]; simp⟩
      · left; omega
      · right; split_ifs <;> omega
      · right; split_ifs <;> omega
    · refine ⟨⟨?_, ?_, ?_⟩, by rw [h2h, Nat.mod_self], by rw [hsum]; simp⟩
      · by_cases h5 : 5 * n < 12 * j0.val
        · left; omega
        · right; split_ifs <;> omega
      · by_cases h5 : 5 * n < 12 * j1.val
        · left; omega
        · right; split_ifs <;> omega
      · left; omega

lemma Fam1a0Set_card {n : ℕ} (hn : 3 ≤ n) :
    (Fam1a0Set n).card =
      ((8 * n + 11) / 12 - (7 * n) / 12 - 1) +
      if 2 ∣ n then ((7 * n + 11) / 12 - (2 * n) / 12 - 1) - (if 12 ∣ n then 1 else 0) else 0 := by
  have hn0 : 0 < n := by omega
  let A : Finset (Fin n × Fin n × Fin n) :=
    ((Finset.univ : Finset (Fin n)).filter (fun j0 => 7 * n < 12 * j0.val ∧ 12 * j0.val < 8 * n)).image
      (fun j0 => (j0, ⟨(n - j0.val) % n, Nat.mod_lt _ hn0⟩, ⟨0, hn0⟩))
  let B : Finset (Fin n × Fin n × Fin n) :=
    if 2 ∣ n then
      ((Finset.univ : Finset (Fin n)).filter (fun j0 => 2 * n < 12 * j0.val ∧ 12 * j0.val < 7 * n ∧ 12 * j0.val ≠ 5 * n)).image
        (fun j0 => (j0, ⟨(n - j0.val) % n, Nat.mod_lt _ hn0⟩, ⟨n / 2, by omega⟩))
    else ∅
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro t htA htB
    rcases Finset.mem_image.mp htA with ⟨a, _, rfl⟩
    by_cases h2 : 2 ∣ n
    · simp only [B, if_pos h2, Finset.mem_image] at htB
      rcases htB with ⟨b, _, hb⟩
      have := congrArg (fun x : Fin n × Fin n × Fin n => x.2.2.val) hb
      dsimp at this; omega
    · simp [B, if_neg h2] at htB
  have heq : Fam1a0Set n = A ∪ B := by
    ext ⟨j0, j1, j2⟩
    rw [mem_Fam1a0_iff hn, Finset.mem_union]
    dsimp only
    constructor
    · rintro (⟨h20, hsum, h7, h8⟩ | ⟨h2d, h2h, hsum, h2, h7, hne5⟩)
      · left
        refine Finset.mem_image.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h7, h8⟩, ?_⟩
        refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
        · dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · dsimp; omega
      · right
        simp only [B, if_pos h2d, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨j0, ⟨h2, h7, hne5⟩, Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩
        · dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · dsimp; omega
    · rintro (hA | hB)
      · left
        rcases Finset.mem_image.mp hA with ⟨a, ha, heq'⟩
        have hf := (Finset.mem_filter.mp ha).2
        rcases Prod.mk.inj heq' with ⟨rfl, h23⟩
        rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
        dsimp
        rw [Nat.mod_eq_of_lt (by omega)]
        exact ⟨rfl, by omega, hf.1, hf.2⟩
      · right
        by_cases h2d : 2 ∣ n
        · simp only [B, if_pos h2d, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hB
          rcases hB with ⟨a, ⟨h2, h7, hne5⟩, heq'⟩
          rcases Prod.mk.inj heq' with ⟨rfl, h23⟩
          rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
          dsimp
          rw [Nat.mod_eq_of_lt (by omega)]
          exact ⟨h2d, by omega, by omega, h2, h7, hne5⟩
        · simp [B, if_neg h2d] at hB
  rw [heq, Finset.card_union_of_disjoint hdisj]
  have hAc : A.card = (8 * n + 11) / 12 - (7 * n) / 12 - 1 := by
    rw [Finset.card_image_of_injOn (fun x _ y _ h => (Prod.mk.inj h).1)]
    exact card_filter_Ioo12 hn0 (by omega) (by omega)
  have hBc : B.card = if 2 ∣ n then ((7 * n + 11) / 12 - (2 * n) / 12 - 1) - (if 12 ∣ n then 1 else 0) else 0 := by
    by_cases h2d : 2 ∣ n
    · rw [if_pos h2d]
      simp only [B, if_pos h2d]
      rw [Finset.card_image_of_injOn (fun x _ y _ h => (Prod.mk.inj h).1)]
      have h1 := card_filter_Ioo12_ne hn0 (L := 2) (R := 7) (K := 5) (by omega) (by omega) (by omega)
      have h12iff : (12 ∣ 5 * n) ↔ (12 ∣ n) := by
        constructor
        · rintro ⟨k, hk⟩; exact ⟨(n / 12), by omega⟩
        · rintro ⟨k, hk⟩; exact ⟨5 * k, by omega⟩
      simpa only [h12iff] using h1
    · rw [if_neg h2d]; simp [B, if_neg h2d]
  rw [hAc, hBc]

lemma Fam1aSet_card {n : ℕ} (hn : 3 ≤ n) :
    (Fam1aSet n).card = 3 * (Fam1a0Set n).card - if 2 ∣ n then 2 else 0 := by
  have hn0 : 0 < n := by omega
  let S0 := Fam1a0Set n
  let S1 := S0.image cycT
  let S2 := S1.image cycT
  have hS1c : S1.card = S0.card := Finset.card_image_of_injective _ cycT_inj
  have hS2c : S2.card = S0.card := by rw [Finset.card_image_of_injective _ cycT_inj, hS1c]
  have hunion : Fam1aSet n = S0 ∪ S1 ∪ S2 := by
    ext ⟨a, b, c⟩
    simp only [Fam1aSet, S0, S1, S2, Fam1a0Set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, cycT]
    simp only [isFam1a, offTriple]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, ha | hb | hc⟩
      · left; left; exact ⟨⟨h1, h2, h3⟩, ha⟩
      · right; exact ⟨(c, a, b), ⟨(b, c, a), ⟨⟨h2, h3, h1⟩, hb⟩, rfl⟩, rfl⟩
      · left; right; exact ⟨(c, a, b), ⟨⟨h3, h1, h2⟩, hc⟩, rfl⟩
    · rintro ((⟨h, ha⟩ | ⟨⟨x, y, z⟩, ⟨h, hc⟩, heq⟩) | ⟨⟨x, y, z⟩, ⟨⟨u, v, w⟩, ⟨h, hb⟩, heq1⟩, heq2⟩)
      · exact ⟨h, Or.inl ha⟩
      · rcases Prod.mk.inj heq with ⟨rfl, h23⟩; rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
        exact ⟨⟨h.2.1, h.2.2, h.1⟩, Or.inr (Or.inr hc)⟩
      · rcases Prod.mk.inj heq1 with ⟨rfl, h23⟩; rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj heq2 with ⟨rfl, h23'⟩; rcases Prod.mk.inj h23' with ⟨rfl, rfl⟩
        exact ⟨⟨h.2.2, h.1, h.2.1⟩, Or.inr (Or.inl hb)⟩
  -- Intersection S0 ∩ S1 = if 2 ∣ n then {(n/2, n/2, n/2)} else ∅, and S0 ∩ S1 = S1 ∩ S2 = S2 ∩ S0!
  have hmem_S1 : ∀ t, t ∈ S1 ↔ (t.2.2, t.1, t.2.1) ∈ S0 := by
    intro ⟨a, b, c⟩
    simp only [S1, Finset.mem_image, cycT]
    constructor
    · rintro ⟨⟨x, y, z⟩, h, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, h23⟩; rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩; exact h
    · intro h; exact ⟨(c, a, b), h, rfl⟩
  have hmem_S2 : ∀ t, t ∈ S2 ↔ (t.2.1, t.2.2, t.1) ∈ S0 := by
    intro ⟨a, b, c⟩
    simp only [S2, Finset.mem_image, hmem_S1, cycT]
    constructor
    · rintro ⟨⟨x, y, z⟩, h, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, h23⟩; rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩; exact h
    · intro h; exact ⟨(c, a, b), h, rfl⟩
  split_ifs with h2d
  · let mid : Fin n × Fin n × Fin n := (⟨n / 2, by omega⟩, ⟨n / 2, by omega⟩, ⟨n / 2, by omega⟩)
    have hmid0 : mid ∈ S0 := by
      rw [show S0 = Fam1a0Set n from rfl, mem_Fam1a0_iff hn]; right
      dsimp [mid]; exact ⟨h2d, by omega, by omega, by omega, by omega, by omega⟩
    have h01 : S0 ∩ S1 = {mid} := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_inter, Finset.mem_singleton, hmem_S1, show S0 = Fam1a0Set n from rfl,
        mem_Fam1a0_iff hn, Prod.mk.injEq, Fin.ext_iff, mid]
      constructor
      · rintro ⟨h1, h2⟩; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
      · rintro ⟨ha, hb, hc⟩
        exact ⟨Or.inr ⟨h2d, by omega, by omega, by omega, by omega, by omega⟩,
               Or.inr ⟨h2d, by omega, by omega, by omega, by omega, by omega⟩⟩
    have h2_01 : (S0 ∪ S1) ∩ S2 = {mid} := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton, hmem_S1, hmem_S2,
        show S0 = Fam1a0Set n from rfl, mem_Fam1a0_iff hn, Prod.mk.injEq, Fin.ext_iff, mid]
      constructor
      · rintro ⟨h1 | h1, h2⟩ <;> (rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega)
      · rintro ⟨ha, hb, hc⟩
        exact ⟨Or.inl (Or.inr ⟨h2d, by omega, by omega, by omega, by omega, by omega⟩),
               Or.inr ⟨h2d, by omega, by omega, by omega, by omega, by omega⟩⟩
    have hu1 := Finset.card_union_add_card_inter S0 S1
    have hu2 := Finset.card_union_add_card_inter (S0 ∪ S1) S2
    rw [h01, Finset.card_singleton, hS1c] at hu1
    rw [h2_01, Finset.card_singleton, hS2c, ← hunion] at hu2
    have hS0 : S0.card = (Fam1a0Set n).card := rfl
    omega
  · have hd01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro ⟨a, b, c⟩ h1 h2
      rw [hmem_S1] at h2
      rw [show S0 = Fam1a0Set n from rfl, mem_Fam1a0_iff hn] at h1 h2
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · dsimp at h1 h2; omega
        · exact h2d h2.1
      · exact h2d h1.1
    have hd012 : Disjoint (S0 ∪ S1) S2 := by
      rw [Finset.disjoint_left]; intro ⟨a, b, c⟩ h1 h2
      rw [hmem_S2] at h2; rw [Finset.mem_union, hmem_S1] at h1
      simp only [show S0 = Fam1a0Set n from rfl, mem_Fam1a0_iff hn] at h1 h2
      rcases h2 with h2 | h2
      · rcases h1 with (h1 | h1) | (h1 | h1)
        · omega
        · exact h2d h1.1
        · omega
        · exact h2d h1.1
      · exact h2d h2.1
    rw [hunion, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01, hS1c, hS2c]
    have hS0 : S0.card = (Fam1a0Set n).card := rfl
    omega

/-- Helper: exact 1-parameter characterization of `Fam1b0Set n`. -/
lemma mem_Fam1b0_iff {n : ℕ} (hn : 3 ≤ n) (t : Fin n × Fin n × Fin n) :
    t ∈ Fam1b0Set n ↔
      4 ∣ n ∧
      let m := n / 4
      ((t.2.1.val = (t.1.val + m) % n ∧ t.2.2.val = (2 * t.1.val + 3 * m) % n ∧
        4 * n < 12 * t.1.val ∧ 12 * t.1.val < 5 * n) ∨
       (t.2.1.val = (t.1.val + 3 * m) % n ∧ t.2.2.val = (2 * t.1.val + 3 * m) % n ∧
        5 * n < 12 * t.1.val ∧ 12 * t.1.val < 10 * n ∧ 12 * t.1.val ≠ 7 * n ∧ 12 * t.1.val ≠ 8 * n)) := by
  have hn0 : 0 < n := by omega
  rcases t with ⟨j0, j1, j2⟩
  rw [Fam1b0Set, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, offTriple, isFam1b0]
  have hj0 := j0.isLt; have hj1 := j1.isLt; have hj2 := j2.isLt
  rw [offsideCross_iff_regions hn0 hj0 hj1, offsideCross_iff_regions hn0 hj1 hj2, offsideCross_iff_regions hn0 hj2 hj0]
  dsimp only
  constructor
  · rintro ⟨⟨h01, h12, h20⟩, hsum, hdiff⟩
    obtain ⟨k, hk_def⟩ : ∃ k : ℤ, k = (4 * ((j0.val : ℤ) - j1.val)) / (2 * (n : ℤ)) := ⟨_, rfl⟩
    have hk_eq : 4 * ((j0.val : ℤ) - j1.val) = (n : ℤ) * (2 * k + 1) := by
      have hdiv := Int.emod_add_mul_ediv (4 * ((j0.val : ℤ) - j1.val)) (2 * (n : ℤ))
      rw [hdiff, ← hk_def] at hdiv
      linarith
    have h4n : 4 ∣ n := by
      have hmod4 : ((n : ℤ) * (2 * k + 1)) % 4 = 0 := by rw [← hk_eq]; omega
      rw [Int.mul_emod] at hmod4
      have hodd : (2 * k + 1) % 4 = 1 ∨ (2 * k + 1) % 4 = 3 := by omega
      have hn4 : (n : ℤ) % 4 = 0 := by
        rcases hodd with h | h <;> rw [h] at hmod4 <;> omega
      exact ⟨n / 4, by omega⟩
    refine ⟨h4n, ?_⟩
    set m := n / 4
    have hm4 : n = 4 * m := by omega
    have hm0 : 0 < m := by omega
    have hdiff_m : (j0.val : ℤ) - j1.val = (m : ℤ) * (2 * k + 1) := by
      have : (n : ℤ) = 4 * (m : ℤ) := by omega
      nlinarith
    have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := by
      have : -2 ≤ k ∧ k ≤ 1 := by constructor <;> nlinarith
      omega
    obtain ⟨q, hq_def⟩ : ∃ q : ℤ, q = (2 * ((j0.val : ℤ) + j1.val - j2.val)) / (n : ℤ) := ⟨_, rfl⟩
    have hsum_m : (j0.val : ℤ) + j1.val - j2.val = 2 * (m : ℤ) * q := by
      have hdiv := Int.emod_add_mul_ediv (2 * ((j0.val : ℤ) + j1.val - j2.val)) (n : ℤ)
      rw [hsum, ← hq_def] at hdiv
      have : (n : ℤ) = 4 * (m : ℤ) := by omega
      nlinarith
    have hq_cases : q = -1 ∨ q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
      have : -1 ≤ q ∧ q ≤ 3 := by constructor <;> nlinarith
      omega
    clear hk_def hq_def
    rcases hk_cases with rfl | rfl | rfl | rfl
    · exfalso
      have hj1v : j1.val = j0.val + 3 * m := by omega
      rcases h01 with h01 | h01
      · omega
      · split_ifs at h01 <;> omega
    · have hj1v : j1.val = j0.val + m := by omega
      have h45 : 4 * n < 12 * j0.val ∧ 12 * j0.val < 5 * n := by
        rcases h01 with h01 | h01
        · omega
        · split_ifs at h01 <;> omega
      have hj1eq : j1.val = (j0.val + m) % n := by rw [Nat.mod_eq_of_lt (by omega)]; exact hj1v
      have hq1 : q = 1 := by
        rcases hq_cases with rfl | rfl | rfl | rfl | rfl
        · omega
        · exfalso
          have hj2v : j2.val = 2 * j0.val + m := by omega
          rcases h12 with h12 | h12
          · omega
          · split_ifs at h12 <;> omega
        · rfl
        · exfalso
          have hj2v : j2.val = 2 * j0.val - 3 * m := by omega
          rcases h12 with h12 | h12
          · omega
          · split_ifs at h12 <;> omega
        · omega
      have hj2v : j2.val = 2 * j0.val - m := by rw [hq1] at hsum_m; omega
      have hj2eq : j2.val = (2 * j0.val + 3 * m) % n := by
        rw [show 2 * j0.val + 3 * m = (2 * j0.val - m) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        exact hj2v
      exact Or.inl ⟨hj1eq, hj2eq, h45.1, h45.2⟩
    · have hj1v : j1.val = j0.val - m := by omega
      have h510 : 5 * n < 12 * j0.val ∧ 12 * j0.val < 10 * n ∧ 12 * j0.val ≠ 7 * n ∧ 12 * j0.val ≠ 8 * n := by
        rcases h01 with h01 | h01
        · omega
        · split_ifs at h01 <;> omega
      have hj1eq : j1.val = (j0.val + 3 * m) % n := by
        rw [show j0.val + 3 * m = (j0.val - m) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        exact hj1v
      have hq02 : q = 0 ∨ q = 2 := by
        rcases hq_cases with rfl | rfl | rfl | rfl | rfl
        · omega
        · exact Or.inl rfl
        · exfalso
          have hj2v : j2.val = 2 * j0.val - 3 * m := by omega
          rcases h12 with h12 | h12
          · omega
          · split_ifs at h12 <;> omega
        · exact Or.inr rfl
        · omega
      have hj2eq : j2.val = (2 * j0.val + 3 * m) % n := by
        rcases hq02 with rfl | rfl
        · have hj2v : j2.val = 2 * j0.val - m := by omega
          rw [show 2 * j0.val + 3 * m = (2 * j0.val - m) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          exact hj2v
        · have hj2v : j2.val = 2 * j0.val - 5 * m := by omega
          rw [show 2 * j0.val + 3 * m = (2 * j0.val - 5 * m) + 2 * n by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          exact hj2v
      exact Or.inr ⟨hj1eq, hj2eq, h510.1, h510.2.1, h510.2.2.1, h510.2.2.2⟩
    · exfalso
      have hj0v : j0.val = j1.val + 3 * m := by omega
      rcases h01 with h01 | h01
      · omega
      · split_ifs at h01 <;> omega
  · rintro ⟨h4n, hcases⟩
    set m := n / 4
    have hm4 : n = 4 * m := by omega
    rcases hcases with ⟨hj1eq, hj2eq, h4, h5⟩ | ⟨hj1eq, hj2eq, h5, h10, hne7, hne8⟩
    · have hj1v : j1.val = j0.val + m := by rw [hj1eq, Nat.mod_eq_of_lt (by omega)]
      have hj2v : j2.val = 2 * j0.val - m := by
        rw [hj2eq, show 2 * j0.val + 3 * m = (2 * j0.val - m) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · right; split_ifs <;> omega
      · left; omega
      · left; omega
      · rw [show 2 * ((j0.val : ℤ) + j1.val - j2.val) = 0 + 1 * (n : ℤ) by omega,
            Int.add_mul_emod_self_right, Int.zero_emod]
      · rw [show 4 * ((j0.val : ℤ) - j1.val) = (n : ℤ) + (-1) * (2 * (n : ℤ)) by omega,
            Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    · have hj1v : j1.val = j0.val - m := by
        rw [hj1eq, show j0.val + 3 * m = (j0.val - m) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hj2v : (2 * j0.val < 5 * m ∧ j2.val = 2 * j0.val - m) ∨
          (5 * m ≤ 2 * j0.val ∧ j2.val = 2 * j0.val - 5 * m) := by
        by_cases h5m : 2 * j0.val < 5 * m
        · left; refine ⟨h5m, ?_⟩
          rw [hj2eq, show 2 * j0.val + 3 * m = (2 * j0.val - m) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · right; refine ⟨by omega, ?_⟩
          rw [hj2eq, show 2 * j0.val + 3 * m = (2 * j0.val - 5 * m) + 2 * n by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · left; omega
      · rcases hj2v with ⟨h5m, hj2v⟩ | ⟨h5m, hj2v⟩
        · right; split_ifs <;> omega
        · by_cases h8 : 12 * j0.val < 8 * n
          · right; split_ifs <;> omega
          · left; omega
      · rcases hj2v with ⟨h5m, hj2v⟩ | ⟨h5m, hj2v⟩
        · by_cases h7 : 12 * j0.val < 7 * n
          · left; omega
          · right; split_ifs <;> omega
        · right; split_ifs <;> omega
      · rcases hj2v with ⟨h5m, hj2v⟩ | ⟨h5m, hj2v⟩
        · rw [show 2 * ((j0.val : ℤ) + j1.val - j2.val) = 0 by omega, Int.zero_emod]
        · rw [show 2 * ((j0.val : ℤ) + j1.val - j2.val) = 0 + 2 * (n : ℤ) by omega,
              Int.add_mul_emod_self_right, Int.zero_emod]
      · rw [show 4 * ((j0.val : ℤ) - j1.val) = (n : ℤ) by omega,
            Int.emod_eq_of_lt (by omega) (by omega)]

lemma Fam1b0Set_card {n : ℕ} (hn : 3 ≤ n) :
    (Fam1b0Set n).card =
      if 4 ∣ n then
        ((5 * n + 11) / 12 - (4 * n) / 12 - 1) +
        (((10 * n + 11) / 12 - (5 * n) / 12 - 1) - (if 12 ∣ n then 1 else 0) - (if 3 ∣ n then 1 else 0))
      else 0 := by
  have hn0 : 0 < n := by omega
  by_cases h4n : 4 ∣ n
  · rw [if_pos h4n]
    set m := n / 4
    let A : Finset (Fin n × Fin n × Fin n) :=
      ((Finset.univ : Finset (Fin n)).filter (fun j0 => 4 * n < 12 * j0.val ∧ 12 * j0.val < 5 * n)).image
        (fun j0 => (j0, ⟨(j0.val + m) % n, Nat.mod_lt _ hn0⟩, ⟨(2 * j0.val + 3 * m) % n, Nat.mod_lt _ hn0⟩))
    let B : Finset (Fin n × Fin n × Fin n) :=
      ((Finset.univ : Finset (Fin n)).filter
        (fun j0 => 5 * n < 12 * j0.val ∧ 12 * j0.val < 10 * n ∧ 12 * j0.val ≠ 7 * n ∧ 12 * j0.val ≠ 8 * n)).image
        (fun j0 => (j0, ⟨(j0.val + 3 * m) % n, Nat.mod_lt _ hn0⟩, ⟨(2 * j0.val + 3 * m) % n, Nat.mod_lt _ hn0⟩))
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro t htA htB
      rcases Finset.mem_image.mp htA with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp htB with ⟨b, hb, heq⟩
      have hab : a = b := (Prod.mk.inj heq).1.symm
      subst hab
      have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp hb).2; omega
    have heq : Fam1b0Set n = A ∪ B := by
      ext ⟨j0, j1, j2⟩
      rw [mem_Fam1b0_iff hn, Finset.mem_union]
      simp only [h4n, true_and]
      constructor
      · rintro (⟨h1, h2, h4, h5⟩ | ⟨h1, h2, h5, h10, hne7, hne8⟩)
        · left; exact Finset.mem_image.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4, h5⟩,
            Prod.ext rfl (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))⟩
        · right; exact Finset.mem_image.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5, h10, hne7, hne8⟩,
            Prod.ext rfl (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))⟩
      · rintro (hA | hB)
        · left; rcases Finset.mem_image.mp hA with ⟨a, ha, heq'⟩
          have hf := (Finset.mem_filter.mp ha).2
          rcases Prod.mk.inj heq' with ⟨rfl, h23⟩; rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl, hf.1, hf.2⟩
        · right; rcases Finset.mem_image.mp hB with ⟨a, ha, heq'⟩
          have hf := (Finset.mem_filter.mp ha).2
          rcases Prod.mk.inj heq' with ⟨rfl, h23⟩; rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2⟩
    rw [heq, Finset.card_union_of_disjoint hdisj]
    have hAc : A.card = (5 * n + 11) / 12 - (4 * n) / 12 - 1 := by
      rw [Finset.card_image_of_injOn (fun x _ y _ h => (Prod.mk.inj h).1)]
      exact card_filter_Ioo12 hn0 (by omega) (by omega)
    have hBc : B.card = ((10 * n + 11) / 12 - (5 * n) / 12 - 1) - (if 12 ∣ n then 1 else 0) - (if 3 ∣ n then 1 else 0) := by
      rw [Finset.card_image_of_injOn (fun x _ y _ h => (Prod.mk.inj h).1)]
      set S1 := (Finset.univ : Finset (Fin n)).filter (fun j0 => 5 * n < 12 * j0.val ∧ 12 * j0.val < 10 * n ∧ 12 * j0.val ≠ 7 * n)
      set S2 := (Finset.univ : Finset (Fin n)).filter (fun j0 => 5 * n < 12 * j0.val ∧ 12 * j0.val < 10 * n ∧ 12 * j0.val ≠ 7 * n ∧ 12 * j0.val ≠ 8 * n)
      have hS1 : S1.card = ((10 * n + 11) / 12 - (5 * n) / 12 - 1) - (if 12 ∣ n then 1 else 0) := by
        have h1 := card_filter_Ioo12_ne hn0 (L := 5) (R := 10) (K := 7) (by omega) (by omega) (by omega)
        have h12iff : (12 ∣ 7 * n) ↔ (12 ∣ n) := by
          constructor
          · rintro ⟨k, hk⟩; exact ⟨n / 12, by omega⟩
          · rintro ⟨k, hk⟩; exact ⟨7 * k, by omega⟩
        simpa only [h12iff] using h1
      by_cases h3d : 3 ∣ n
      · rw [if_pos h3d]
        let x8 : Fin n := ⟨2 * (n / 3), by omega⟩
        have hx8 : 12 * x8.val = 8 * n := by dsimp [x8]; omega
        have hxS1 : x8 ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hS2eq : S2 = S1.erase x8 := by
          ext j; simp only [S2, S1, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2, h3, h4⟩; exact ⟨fun heq => h4 (by rw [heq]; exact hx8), h1, h2, h3⟩
          · rintro ⟨hne, h1, h2, h3⟩; exact ⟨h1, h2, h3, fun heq => hne (Fin.ext (by omega))⟩
        rw [hS2eq, Finset.card_erase_of_mem hxS1, hS1]
      · rw [if_neg h3d]
        have hS2eq : S2 = S1 := by
          ext j; simp only [S2, S1, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, fun heq => h3d ⟨j.val / 2, by omega⟩⟩⟩
        rw [hS2eq, hS1]; omega
    rw [hAc, hBc]
  · rw [if_neg h4n]
    have hemp : Fam1b0Set n = ∅ := by
      ext t; simp only [mem_Fam1b0_iff hn, Finset.notMem_empty, iff_false]; exact fun h => h4n h.1
    rw [hemp, Finset.card_empty]

/-- Linear (modulo-free) form of `mem_Fam1b0_iff`, ideal for `omega`. -/
lemma mem_Fam1b0_lin {n : ℕ} (hn : 3 ≤ n) (t : Fin n × Fin n × Fin n) :
    t ∈ Fam1b0Set n ↔ 4 ∣ n ∧
      let m := n / 4
      ((t.2.1.val = t.1.val + m ∧ t.2.2.val + m = 2 * t.1.val ∧
        4 * n < 12 * t.1.val ∧ 12 * t.1.val < 5 * n) ∨
       (t.2.1.val + m = t.1.val ∧
        (t.2.2.val + m = 2 * t.1.val ∨ t.2.2.val + 5 * m = 2 * t.1.val) ∧
        5 * n < 12 * t.1.val ∧ 12 * t.1.val < 10 * n ∧
        12 * t.1.val ≠ 7 * n ∧ 12 * t.1.val ≠ 8 * n)) := by
  rw [mem_Fam1b0_iff hn]
  have hlt1 := t.1.isLt; have hlt2 := t.2.1.isLt; have hlt3 := t.2.2.isLt
  constructor
  · rintro ⟨h4, h⟩
    refine ⟨h4, ?_⟩
    set m := n / 4
    have hm4 : n = 4 * m := by omega
    rcases h with ⟨h1, h2, h4l, h5r⟩ | ⟨h1, h2, h5l, h10r, hne7, hne8⟩
    · left
      rw [Nat.mod_eq_of_lt (by omega)] at h1
      rw [show 2 * t.1.val + 3 * m = (2 * t.1.val - m) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at h2
      exact ⟨h1, by omega, h4l, h5r⟩
    · right
      rw [show t.1.val + 3 * m = (t.1.val - m) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at h1
      refine ⟨by omega, ?_, h5l, h10r, hne7, hne8⟩
      by_cases h5m : 2 * t.1.val < 5 * m
      · left
        rw [show 2 * t.1.val + 3 * m = (2 * t.1.val - m) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at h2
        omega
      · right
        rw [show 2 * t.1.val + 3 * m = (2 * t.1.val - 5 * m) + 2 * n by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)] at h2
        omega
  · rintro ⟨h4, h⟩
    refine ⟨h4, ?_⟩
    set m := n / 4
    have hm4 : n = 4 * m := by omega
    rcases h with ⟨h1, h2, h4l, h5r⟩ | ⟨h1, h2, h5l, h10r, hne7, hne8⟩
    · left
      refine ⟨?_, ?_, h4l, h5r⟩
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show 2 * t.1.val + 3 * m = t.2.2.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · right
      refine ⟨?_, ?_, h5l, h10r, hne7, hne8⟩
      · rw [show t.1.val + 3 * m = t.2.1.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rcases h2 with h2 | h2
        · rw [show 2 * t.1.val + 3 * m = t.2.2.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · rw [show 2 * t.1.val + 3 * m = t.2.2.val + 2 * n by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

lemma Fam1bSet_card {n : ℕ} (hn : 3 ≤ n) :
    (Fam1bSet n).card = if 4 ∣ n then 3 * (Fam1b0Set n).card - 3 else 0 := by
  have hn0 : 0 < n := by omega
  let S0 := Fam1b0Set n
  let S1 := S0.image cycT
  let S2 := S1.image cycT
  have hS1c : S1.card = S0.card := Finset.card_image_of_injective _ cycT_inj
  have hS2c : S2.card = S0.card := by rw [Finset.card_image_of_injective _ cycT_inj, hS1c]
  have hunion : Fam1bSet n = S0 ∪ S1 ∪ S2 := by
    ext ⟨a, b, c⟩
    simp only [Fam1bSet, S0, S1, S2, Fam1b0Set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, cycT]
    simp only [isFam1b, offTriple]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, ha | hb | hc⟩
      · left; left; exact ⟨⟨h1, h2, h3⟩, ha⟩
      · right; exact ⟨(c, a, b), ⟨(b, c, a), ⟨⟨h2, h3, h1⟩, hb⟩, rfl⟩, rfl⟩
      · left; right; exact ⟨(c, a, b), ⟨⟨h3, h1, h2⟩, hc⟩, rfl⟩
    · rintro ((⟨h, ha⟩ | ⟨⟨x, y, z⟩, ⟨h, hc⟩, heq⟩) | ⟨⟨x, y, z⟩, ⟨⟨u, v, w⟩, ⟨h, hb⟩, heq1⟩, heq2⟩)
      · exact ⟨h, Or.inl ha⟩
      · rcases Prod.mk.inj heq with ⟨rfl, h23⟩; rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
        exact ⟨⟨h.2.1, h.2.2, h.1⟩, Or.inr (Or.inr hc)⟩
      · rcases Prod.mk.inj heq1 with ⟨rfl, h23⟩; rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj heq2 with ⟨rfl, h23'⟩; rcases Prod.mk.inj h23' with ⟨rfl, rfl⟩
        exact ⟨⟨h.2.2, h.1, h.2.1⟩, Or.inr (Or.inl hb)⟩
  have hmem_S1 : ∀ t, t ∈ S1 ↔ (t.2.2, t.1, t.2.1) ∈ S0 := by
    intro ⟨a, b, c⟩; simp only [S1, Finset.mem_image, cycT]
    constructor
    · rintro ⟨⟨x, y, z⟩, h, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, h23⟩; rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩; exact h
    · intro h; exact ⟨(c, a, b), h, rfl⟩
  have hmem_S2 : ∀ t, t ∈ S2 ↔ (t.2.1, t.2.2, t.1) ∈ S0 := by
    intro ⟨a, b, c⟩; simp only [S2, Finset.mem_image, hmem_S1, cycT]
    constructor
    · rintro ⟨⟨x, y, z⟩, h, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, h23⟩; rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩; exact h
    · intro h; exact ⟨(c, a, b), h, rfl⟩
  split_ifs with h4n
  · set m := n / 4
    have hm4 : n = 4 * m := by omega
    let p01 : Fin n × Fin n × Fin n := (⟨2 * m, by omega⟩, ⟨m, by omega⟩, ⟨3 * m, by omega⟩)
    let p02 : Fin n × Fin n × Fin n := (⟨3 * m, by omega⟩, ⟨2 * m, by omega⟩, ⟨m, by omega⟩)
    let p12 : Fin n × Fin n × Fin n := (⟨m, by omega⟩, ⟨3 * m, by omega⟩, ⟨2 * m, by omega⟩)
    have h01 : S0 ∩ S1 = {p01} := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_inter, Finset.mem_singleton, hmem_S1, show S0 = Fam1b0Set n from rfl,
        mem_Fam1b0_lin hn, h4n, true_and, Prod.mk.injEq, Fin.ext_iff, p01]
      constructor
      · rintro ⟨h1, h2⟩; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> (try dsimp only at h1 h2 ⊢) <;> omega
      · rintro ⟨ha, hb, hc⟩; (try dsimp only at ha hb hc)
        exact ⟨Or.inr ⟨by omega, Or.inl (by omega), by omega, by omega, by omega, by omega⟩,
               Or.inr ⟨by omega, Or.inr (by omega), by omega, by omega, by omega, by omega⟩⟩
    have h2_01 : (S0 ∪ S1) ∩ S2 = {p02, p12} := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hmem_S1, hmem_S2,
        show S0 = Fam1b0Set n from rfl, mem_Fam1b0_lin hn, h4n, true_and, Prod.mk.injEq, Fin.ext_iff, p02, p12]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · left; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> (try dsimp only at h1 h2 ⊢) <;> omega
        · right; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> (try dsimp only at h1 h2 ⊢) <;> omega
      · rintro (⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩) <;> (try dsimp only at ha hb hc)
        · exact ⟨Or.inl (Or.inr ⟨by omega, Or.inr (by omega), by omega, by omega, by omega, by omega⟩),
                 Or.inr ⟨by omega, Or.inl (by omega), by omega, by omega, by omega, by omega⟩⟩
        · exact ⟨Or.inr (Or.inr ⟨by omega, Or.inl (by omega), by omega, by omega, by omega, by omega⟩),
                 Or.inr ⟨by omega, Or.inr (by omega), by omega, by omega, by omega, by omega⟩⟩
    have hne : p02 ≠ p12 := by intro h; have := congrArg (fun x => x.1.val) h; dsimp [p02, p12] at this; omega
    have hu1 := Finset.card_union_add_card_inter S0 S1
    have hu2 := Finset.card_union_add_card_inter (S0 ∪ S1) S2
    rw [h01, Finset.card_singleton, hS1c] at hu1
    rw [h2_01, Finset.card_pair hne, hS2c, ← hunion] at hu2
    have hS0 : S0.card = (Fam1b0Set n).card := rfl
    omega
  · have h0 : S0 = ∅ := by
      ext t; simp only [S0, mem_Fam1b0_iff hn, Finset.notMem_empty, iff_false]; exact fun h => h4n h.1
    rw [hunion, h0]; simp [S1, S2, h0]

/-- Exact 1-parameter characterization and count of `Fam2Set n`. -/
lemma mem_Fam2_iff {n : ℕ} (hn : 3 ≤ n) (t : Fin n × Fin n × Fin n) :
    t ∈ Fam2Set n ↔
      6 ∣ n ∧
      let k := n / 6
      ((3 * n < 12 * t.1.val ∧ 12 * t.1.val < 5 * n ∧ t.2.1.val = t.1.val + 2 * k ∧ t.2.2.val = t.1.val + k) ∨
       (3 * n < 12 * t.2.1.val ∧ 12 * t.2.1.val < 5 * n ∧ t.2.2.val = t.2.1.val + 2 * k ∧ t.1.val = t.2.1.val + k) ∨
       (3 * n < 12 * t.2.2.val ∧ 12 * t.2.2.val < 5 * n ∧ t.1.val = t.2.2.val + 2 * k ∧ t.2.1.val = t.2.2.val + k)) := by
  have hn0 : 0 < n := by omega
  rcases t with ⟨j0, j1, j2⟩
  rw [Fam2Set, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, offTriple, isFam2]
  have hj0 := j0.isLt; have hj1 := j1.isLt; have hj2 := j2.isLt
  rw [offsideCross_iff_regions hn0 hj0 hj1, offsideCross_iff_regions hn0 hj1 hj2, offsideCross_iff_regions hn0 hj2 hj0]
  dsimp only
  have hmod6_cases : ∀ (d : ℤ) (r : ℤ), -(n : ℤ) < d → d < (n : ℤ) → (r = 1 ∨ r = 2) →
      (6 * d) % (3 * (n : ℤ)) = r * (n : ℤ) →
      (r = 1 ∧ (6 * d = -5 * (n : ℤ) ∨ 6 * d = -2 * (n : ℤ) ∨ 6 * d = (n : ℤ) ∨ 6 * d = 4 * (n : ℤ))) ∨
      (r = 2 ∧ (6 * d = -4 * (n : ℤ) ∨ 6 * d = -(n : ℤ) ∨ 6 * d = 2 * (n : ℤ) ∨ 6 * d = 5 * (n : ℤ))) := by
    intro d r hlo hhi hr hm
    set q := (6 * d) / (3 * (n : ℤ))
    have hq : 6 * d = 3 * (n : ℤ) * q + r * (n : ℤ) := by
      have := Int.emod_add_mul_ediv (6 * d) (3 * (n : ℤ)); linarith
    rcases hr with rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      have hqrng : q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1 := by
        have : -2 ≤ q ∧ q ≤ 1 := by constructor <;> nlinarith
        omega
      rcases hqrng with h | h | h | h <;> rw [h] at hq <;> omega
    · right; refine ⟨rfl, ?_⟩
      have hqrng : q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1 := by
        have : -2 ≤ q ∧ q ≤ 1 := by constructor <;> nlinarith
        omega
      rcases hqrng with h | h | h | h <;> rw [h] at hq <;> omega
  have hoff_diff_ne : ∀ (x y : ℕ), x < n → y < n →
      ((5 * n < 12 * x ∧ 12 * x < 11 * n ∧ 12 * x < 12 * y + 4 * n ∧ 12 * y < 7 * n ∧ 12 * x ≠ 7 * n ∧ 12 * y ≠ 5 * n) ∨
       (let w0 := if 12 * x < 5 * n then x + n else x
        let w1 := if 12 * y < n then y + n else y
        11 * n < 12 * w0 ∧ 12 * w0 < 17 * n ∧ 7 * n < 12 * w1 ∧ 12 * w1 + 4 * n < 12 * w0)) →
      6 * ((y : ℤ) - x) ≠ (n : ℤ) ∧ 6 * ((y : ℤ) - x) ≠ -5 * (n : ℤ) ∧
      6 * ((y : ℤ) - x) ≠ 4 * (n : ℤ) ∧ 6 * ((y : ℤ) - x) ≠ -2 * (n : ℤ) ∧
      6 * ((y : ℤ) - x) ≠ 5 * (n : ℤ) := by
    intro x y hx hy h
    rcases h with h | h
    · omega
    · dsimp only at h; split_ifs at h <;> omega
  constructor
  · rintro ⟨⟨h01, h12, h20⟩, ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩⟩
    · -- First disjunct: 6*(j2 - j1) ≡ n (mod 3n) -> impossible directly from h12!
      exfalso
      have hc1 : 6 * ((j2.val : ℤ) - j1.val) = -5 * (n : ℤ) ∨ 6 * ((j2.val : ℤ) - j1.val) = -2 * (n : ℤ) ∨
          6 * ((j2.val : ℤ) - j1.val) = (n : ℤ) ∨ 6 * ((j2.val : ℤ) - j1.val) = 4 * (n : ℤ) := by
        rcases hmod6_cases ((j2.val : ℤ) - j1.val) 1 (by omega) (by omega) (Or.inl rfl) (by simpa using hd1) with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · omega
      have hne12 := hoff_diff_ne j1.val j2.val hj1 hj2 h12
      rcases hc1 with h | h | h | h <;> omega
    · -- Second disjunct: 6*(j2 - j1) ≡ 2n (mod 3n) and 6*(j2 - j0) ≡ n (mod 3n)!
      have hc1 : 6 * ((j2.val : ℤ) - j1.val) = -4 * (n : ℤ) ∨ 6 * ((j2.val : ℤ) - j1.val) = -(n : ℤ) ∨
          6 * ((j2.val : ℤ) - j1.val) = 2 * (n : ℤ) ∨ 6 * ((j2.val : ℤ) - j1.val) = 5 * (n : ℤ) := by
        rcases hmod6_cases ((j2.val : ℤ) - j1.val) 2 (by omega) (by omega) (Or.inr rfl) hd1 with ⟨h, _⟩ | ⟨_, h⟩
        · omega
        · exact h
      have hc2 : 6 * ((j2.val : ℤ) - j0.val) = -5 * (n : ℤ) ∨ 6 * ((j2.val : ℤ) - j0.val) = -2 * (n : ℤ) ∨
          6 * ((j2.val : ℤ) - j0.val) = (n : ℤ) ∨ 6 * ((j2.val : ℤ) - j0.val) = 4 * (n : ℤ) := by
        rcases hmod6_cases ((j2.val : ℤ) - j0.val) 1 (by omega) (by omega) (Or.inl rfl) (by simpa using hd2) with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · omega
      have hne01 := hoff_diff_ne j0.val j1.val hj0 hj1 h01
      have hne12 := hoff_diff_ne j1.val j2.val hj1 hj2 h12
      have hne20 := hoff_diff_ne j2.val j0.val hj2 hj0 h20
      have hc1' : 6 * ((j2.val : ℤ) - j1.val) = -(n : ℤ) ∨ 6 * ((j2.val : ℤ) - j1.val) = 2 * (n : ℤ) ∨
          6 * ((j2.val : ℤ) - j1.val) = -4 * (n : ℤ) := by rcases hc1 with h | h | h | h <;> omega
      have hc2' : 6 * ((j2.val : ℤ) - j0.val) = (n : ℤ) ∨ 6 * ((j2.val : ℤ) - j0.val) = -2 * (n : ℤ) ∨
          6 * ((j2.val : ℤ) - j0.val) = 4 * (n : ℤ) := by rcases hc2 with h | h | h | h <;> omega
      have h3n : 3 ∣ n := by rcases hc2' with h | h | h <;> exact ⟨n / 3, by omega⟩
      have hno_all_neg : ∀ (a b c : ℕ), a < n → b < n → c < n →
          ((5 * n < 12 * a ∧ 12 * a < 11 * n ∧ 12 * a < 12 * b + 4 * n ∧ 12 * b < 7 * n ∧ 12 * a ≠ 7 * n ∧ 12 * b ≠ 5 * n) ∨
           (let w0 := if 12 * a < 5 * n then a + n else a; let w1 := if 12 * b < n then b + n else b
            11 * n < 12 * w0 ∧ 12 * w0 < 17 * n ∧ 7 * n < 12 * w1 ∧ 12 * w1 + 4 * n < 12 * w0)) →
          ((5 * n < 12 * b ∧ 12 * b < 11 * n ∧ 12 * b < 12 * c + 4 * n ∧ 12 * c < 7 * n ∧ 12 * b ≠ 7 * n ∧ 12 * c ≠ 5 * n) ∨
           (let w0 := if 12 * b < 5 * n then b + n else b; let w1 := if 12 * c < n then c + n else c
            11 * n < 12 * w0 ∧ 12 * w0 < 17 * n ∧ 7 * n < 12 * w1 ∧ 12 * w1 + 4 * n < 12 * w0)) →
          ((5 * n < 12 * c ∧ 12 * c < 11 * n ∧ 12 * c < 12 * a + 4 * n ∧ 12 * a < 7 * n ∧ 12 * c ≠ 7 * n ∧ 12 * a ≠ 5 * n) ∨
           (let w0 := if 12 * c < 5 * n then c + n else c; let w1 := if 12 * a < n then a + n else a
            11 * n < 12 * w0 ∧ 12 * w0 < 17 * n ∧ 7 * n < 12 * w1 ∧ 12 * w1 + 4 * n < 12 * w0)) →
          (6 * ((c : ℤ) - b) = 2 * (n : ℤ) ∨ 6 * ((c : ℤ) - b) = -4 * (n : ℤ)) →
          (6 * ((c : ℤ) - a) = -2 * (n : ℤ) ∨ 6 * ((c : ℤ) - a) = 4 * (n : ℤ)) → False := by
        intro a b c ha hb hc hab hbc hca h1e h2e
        have hstep : ∀ x y : ℕ, x < n → y < n →
            ((5 * n < 12 * x ∧ 12 * x < 11 * n ∧ 12 * x < 12 * y + 4 * n ∧ 12 * y < 7 * n ∧ 12 * x ≠ 7 * n ∧ 12 * y ≠ 5 * n) ∨
             (let w0 := if 12 * x < 5 * n then x + n else x; let w1 := if 12 * y < n then y + n else y
              11 * n < 12 * w0 ∧ 12 * w0 < 17 * n ∧ 7 * n < 12 * w1 ∧ 12 * w1 + 4 * n < 12 * w0)) →
            (6 * ((y : ℤ) - x) = 2 * (n : ℤ) ∨ 6 * ((y : ℤ) - x) = -4 * (n : ℤ)) →
            (12 * x < 5 * n ∨ 11 * n < 12 * x) := by
          intro x y hx hy hxy hd
          rcases hd with hd | hd <;> rcases hxy with hxy | hxy
          · omega
          · dsimp only at hxy; split_ifs at hxy <;> omega
          · omega
          · dsimp only at hxy; split_ifs at hxy <;> omega
        have hb_bnd := hstep b c hb hc hbc h1e
        have hc_bnd := hstep c a hc ha hca (by rcases h2e with h | h <;> [left; right] <;> omega)
        have ha_bnd := hstep a b ha hb hab (by rcases h1e with h1 | h1 <;> rcases h2e with h2 | h2 <;> omega)
        rcases h1e with h1 | h1 <;> rcases h2e with h2 | h2 <;> omega
      have h6n : 6 ∣ n := by
        by_contra hnot6
        have hodd : n % 2 = 1 := by omega
        have h1e : 6 * ((j2.val : ℤ) - j1.val) = 2 * (n : ℤ) ∨ 6 * ((j2.val : ℤ) - j1.val) = -4 * (n : ℤ) := by
          rcases hc1' with h | h | h <;> omega
        have h2e : 6 * ((j2.val : ℤ) - j0.val) = -2 * (n : ℤ) ∨ 6 * ((j2.val : ℤ) - j0.val) = 4 * (n : ℤ) := by
          rcases hc2' with h | h | h <;> omega
        exact hno_all_neg j0.val j1.val j2.val hj0 hj1 hj2 h01 h12 h20 h1e h2e
      refine ⟨h6n, ?_⟩
      set k := n / 6
      have hk6 : n = 6 * k := by omega
      have h1 : (j2.val : ℤ) - j1.val = -k ∨ (j2.val : ℤ) - j1.val = 2 * k ∨ (j2.val : ℤ) - j1.val = -4 * k := by
        rcases hc1' with h | h | h <;> omega
      have h2 : (j2.val : ℤ) - j0.val = k ∨ (j2.val : ℤ) - j0.val = -2 * k ∨ (j2.val : ℤ) - j0.val = 4 * k := by
        rcases hc2' with h | h | h <;> omega
      have hreg_2k : ∀ x y : ℕ, x < n → y < n → y = x + 2 * k →
          ((5 * n < 12 * x ∧ 12 * x < 11 * n ∧ 12 * x < 12 * y + 4 * n ∧ 12 * y < 7 * n ∧ 12 * x ≠ 7 * n ∧ 12 * y ≠ 5 * n) ∨
           (let w0 := if 12 * x < 5 * n then x + n else x; let w1 := if 12 * y < n then y + n else y
            11 * n < 12 * w0 ∧ 12 * w0 < 17 * n ∧ 7 * n < 12 * w1 ∧ 12 * w1 + 4 * n < 12 * w0)) →
          3 * n < 12 * x ∧ 12 * x < 5 * n := by
        intro x y hx hy heq hxy
        rcases hxy with hxy | hxy
        · omega
        · dsimp only at hxy; split_ifs at hxy <;> omega
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
      · left
        have hreg := hreg_2k j0.val j1.val hj0 hj1 (by omega) h01
        omega
      · right; right
        have hreg := hreg_2k j2.val j0.val hj2 hj0 (by omega) h20
        omega
      · exfalso; omega
      · right; left
        have hreg := hreg_2k j1.val j2.val hj1 hj2 (by omega) h12
        omega
      · exact absurd (hno_all_neg j0.val j1.val j2.val hj0 hj1 hj2 h01 h12 h20 (Or.inl (by omega)) (Or.inl (by omega))) id
      · exact absurd (hno_all_neg j0.val j1.val j2.val hj0 hj1 hj2 h01 h12 h20 (Or.inl (by omega)) (Or.inr (by omega))) id
      · exfalso; omega
      · exact absurd (hno_all_neg j0.val j1.val j2.val hj0 hj1 hj2 h01 h12 h20 (Or.inr (by omega)) (Or.inl (by omega))) id
      · exfalso; omega
  · rintro ⟨h6n, hcases⟩
    set k := n / 6
    have hk6 : n = 6 * k := by omega
    have hmod_r : ∀ (x : ℤ) (q r : ℤ), 0 ≤ r → r < 3 * (n : ℤ) → x = r + q * (3 * (n : ℤ)) →
        x % (3 * (n : ℤ)) = r := fun x q r h0 hlt hx => by
      rw [hx, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 hlt]
    rcases hcases with ⟨h3, h5, h1, h2⟩ | ⟨h3, h5, h1, h2⟩ | ⟨h3, h5, h1, h2⟩
    · refine ⟨⟨?_, ?_, ?_⟩, Or.inr ⟨hmod_r _ (-1) (2 * (n : ℤ)) (by omega) (by omega) (by omega),
          hmod_r _ 0 (n : ℤ) (by omega) (by omega) (by omega)⟩⟩
      · right; split_ifs <;> omega
      · left; omega
      · left; omega
    · refine ⟨⟨?_, ?_, ?_⟩, Or.inr ⟨hmod_r _ 0 (2 * (n : ℤ)) (by omega) (by omega) (by omega),
          hmod_r _ 0 (n : ℤ) (by omega) (by omega) (by omega)⟩⟩
      · left; omega
      · right; split_ifs <;> omega
      · left; omega
    · refine ⟨⟨?_, ?_, ?_⟩, Or.inr ⟨hmod_r _ (-1) (2 * (n : ℤ)) (by omega) (by omega) (by omega),
          hmod_r _ (-1) (n : ℤ) (by omega) (by omega) (by omega)⟩⟩
      · left; omega
      · left; omega
      · right; split_ifs <;> omega

lemma Fam2Set_card {n : ℕ} (hn : 3 ≤ n) :
    (Fam2Set n).card = if 6 ∣ n then 3 * ((5 * n + 11) / 12 - (3 * n) / 12 - 1) else 0 := by
  have hn0 : 0 < n := by omega
  split_ifs with h6n
  · set k := n / 6
    have hk6 : n = 6 * k := by omega
    let I := (Finset.univ : Finset (Fin n)).filter (fun j => 3 * n < 12 * j.val ∧ 12 * j.val < 5 * n)
    have hIc : I.card = (5 * n + 11) / 12 - (3 * n) / 12 - 1 := card_filter_Ioo12 hn0 (by omega) (by omega)
    let A0 : Finset (Fin n × Fin n × Fin n) :=
      I.image (fun j => (j, ⟨(j.val + 2 * k) % n, Nat.mod_lt _ hn0⟩, ⟨(j.val + k) % n, Nat.mod_lt _ hn0⟩))
    let A1 := A0.image cycT
    let A2 := A1.image cycT
    have hA0c : A0.card = I.card := Finset.card_image_of_injOn (fun x _ y _ h => (Prod.mk.inj h).1)
    have hA1c : A1.card = I.card := by rw [Finset.card_image_of_injective _ cycT_inj, hA0c]
    have hA2c : A2.card = I.card := by rw [Finset.card_image_of_injective _ cycT_inj, hA1c]
    have hA0_mem : ∀ t : Fin n × Fin n × Fin n, t ∈ A0 ↔
        3 * n < 12 * t.1.val ∧ 12 * t.1.val < 5 * n ∧ t.2.1.val = t.1.val + 2 * k ∧ t.2.2.val = t.1.val + k := by
      intro ⟨a, b, c⟩; simp only [A0, I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, ⟨h3, h5⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, h23⟩; rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
        dsimp; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact ⟨h3, h5, rfl, rfl⟩
      · rintro ⟨h3, h5, hb, hc⟩
        refine ⟨a, ⟨h3, h5⟩, Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩ <;> dsimp
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hA1_mem : ∀ t : Fin n × Fin n × Fin n, t ∈ A1 ↔
        3 * n < 12 * t.2.2.val ∧ 12 * t.2.2.val < 5 * n ∧ t.1.val = t.2.2.val + 2 * k ∧ t.2.1.val = t.2.2.val + k := by
      intro ⟨a, b, c⟩; simp only [A1, Finset.mem_image, cycT]
      constructor
      · rintro ⟨⟨x, y, z⟩, h, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, h23⟩; rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
        exact (hA0_mem (x, y, z)).mp h
      · intro h; exact ⟨(c, a, b), (hA0_mem (c, a, b)).mpr h, rfl⟩
    have hA2_mem : ∀ t : Fin n × Fin n × Fin n, t ∈ A2 ↔
        3 * n < 12 * t.2.1.val ∧ 12 * t.2.1.val < 5 * n ∧ t.2.2.val = t.2.1.val + 2 * k ∧ t.1.val = t.2.1.val + k := by
      intro ⟨a, b, c⟩; simp only [A2, Finset.mem_image, cycT]
      constructor
      · rintro ⟨⟨x, y, z⟩, h, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, h23⟩; rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
        exact (hA1_mem (x, y, z)).mp h
      · intro h; exact ⟨(c, a, b), (hA1_mem (c, a, b)).mpr h, rfl⟩
    have hunion : Fam2Set n = A0 ∪ A1 ∪ A2 := by
      ext ⟨a, b, c⟩
      rw [mem_Fam2_iff hn, Finset.mem_union, Finset.mem_union, hA0_mem, hA1_mem, hA2_mem]
      constructor
      · rintro ⟨_, h | h | h⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      · rintro ((h | h) | h)
        · exact ⟨h6n, Or.inl h⟩
        · exact ⟨h6n, Or.inr (Or.inr h)⟩
        · exact ⟨h6n, Or.inr (Or.inl h)⟩
    have hd01 : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]; intro t h0 h1; rw [hA0_mem] at h0; rw [hA1_mem] at h1; omega
    have hd012 : Disjoint (A0 ∪ A1) A2 := by
      rw [Finset.disjoint_left]; intro t h01 h2; rw [Finset.mem_union, hA0_mem, hA1_mem] at h01; rw [hA2_mem] at h2
      rcases h01 with h0 | h1 <;> omega
    rw [hunion, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01, hA0c, hA1c, hA2c, hIc]
    omega
  · have hemp : Fam2Set n = ∅ := by
      ext t; simp only [mem_Fam2_iff hn, Finset.notMem_empty, iff_false]; exact fun h => h6n h.1
    rw [hemp, Finset.card_empty]

private lemma hfwd_1a_1b_8_one {u a b c : ℕ}
    (ha : (c = 0 ∧ a + b = 8 * u ∧ 56 * u < 12 * a ∧ 12 * a < 64 * u) ∨
          (2 * c = 8 * u ∧ a + b = 8 * u ∧ 16 * u < 12 * a ∧ 12 * a < 56 * u ∧ 12 * a ≠ 40 * u))
    (hb : ((b = a + 2 * u ∧ c + 2 * u = 2 * a ∧ 32 * u < 12 * a ∧ 12 * a < 40 * u) ∨
           (b + 2 * u = a ∧ (c + 2 * u = 2 * a ∨ c + 10 * u = 2 * a) ∧
            40 * u < 12 * a ∧ 12 * a < 80 * u ∧ 12 * a ≠ 56 * u ∧ 12 * a ≠ 64 * u)) ∨
          ((c = b + 2 * u ∧ a + 2 * u = 2 * b ∧ 32 * u < 12 * b ∧ 12 * b < 40 * u) ∨
           (c + 2 * u = b ∧ (a + 2 * u = 2 * b ∨ a + 10 * u = 2 * b) ∧
            40 * u < 12 * b ∧ 12 * b < 80 * u ∧ 12 * b ≠ 56 * u ∧ 12 * b ≠ 64 * u)) ∨
          ((a = c + 2 * u ∧ b + 2 * u = 2 * c ∧ 32 * u < 12 * c ∧ 12 * c < 40 * u) ∨
           (a + 2 * u = c ∧ (b + 2 * u = 2 * c ∨ b + 10 * u = 2 * c) ∧
            40 * u < 12 * c ∧ 12 * c < 80 * u ∧ 12 * c ≠ 56 * u ∧ 12 * c ≠ 64 * u))) :
    (a = 2 * u ∧ b = 6 * u ∧ c = 4 * u) ∨
    (a = 3 * u ∧ b = 5 * u ∧ c = 4 * u) ∨
    (a = 5 * u ∧ b = 3 * u ∧ c = 0) := by
  rcases ha with ha | ha <;> rcases hb with (hb | hb) | (hb | hb) | (hb | hb) <;> omega

/-- Pairwise overlap `Fam1aSet n ∩ Fam1bSet n`: card `9` if `8 ∣ n`, `3` if `4 ∣ n ∧ ¬8 ∣ n`, `0` otherwise. -/
lemma Fam1a_inter_Fam1b_card {n : ℕ} (hn : 3 ≤ n) :
    (Fam1aSet n ∩ Fam1bSet n).card = if 8 ∣ n then 9 else if 4 ∣ n then 3 else 0 := by
  have hn0 : 0 < n := by omega
  have hmem_1a : ∀ t : Fin n × Fin n × Fin n, t ∈ Fam1aSet n ↔
      t ∈ Fam1a0Set n ∨ (t.2.1, t.2.2, t.1) ∈ Fam1a0Set n ∨ (t.2.2, t.1, t.2.1) ∈ Fam1a0Set n := by
    intro ⟨a, b, c⟩
    rw [Fam1aSet, Fam1a0Set, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, isFam1a, offTriple]; tauto
  have hmem_1b : ∀ t : Fin n × Fin n × Fin n, t ∈ Fam1bSet n ↔
      t ∈ Fam1b0Set n ∨ (t.2.1, t.2.2, t.1) ∈ Fam1b0Set n ∨ (t.2.2, t.1, t.2.1) ∈ Fam1b0Set n := by
    intro ⟨a, b, c⟩
    rw [Fam1bSet, Fam1b0Set, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, isFam1b, offTriple]; tauto
  by_cases h4n : 4 ∣ n
  · set m := n / 4
    have hm4 : n = 4 * m := by omega
    have h2n : 2 ∣ n := ⟨2 * m, by omega⟩
    let p1 : Fin n × Fin n × Fin n := (⟨m, by omega⟩, ⟨3 * m, by omega⟩, ⟨2 * m, by omega⟩)
    let p2 : Fin n × Fin n × Fin n := (⟨3 * m, by omega⟩, ⟨2 * m, by omega⟩, ⟨m, by omega⟩)
    let p3 : Fin n × Fin n × Fin n := (⟨2 * m, by omega⟩, ⟨m, by omega⟩, ⟨3 * m, by omega⟩)
    by_cases h8n : 8 ∣ n
    · rw [if_pos h8n]
      set u := n / 8
      have hu8 : n = 8 * u := by omega
      have hm2u : m = 2 * u := by omega
      have hfwd8 : ∀ a b c : Fin n, (a, b, c) ∈ Fam1aSet n ∩ Fam1bSet n →
          (a.val = 2 * u ∧ b.val = 6 * u ∧ c.val = 4 * u) ∨
          (a.val = 6 * u ∧ b.val = 4 * u ∧ c.val = 2 * u) ∨
          (a.val = 4 * u ∧ b.val = 2 * u ∧ c.val = 6 * u) ∨
          (a.val = 3 * u ∧ b.val = 5 * u ∧ c.val = 4 * u) ∨
          (a.val = 5 * u ∧ b.val = 4 * u ∧ c.val = 3 * u) ∨
          (a.val = 4 * u ∧ b.val = 3 * u ∧ c.val = 5 * u) ∨
          (a.val = 5 * u ∧ b.val = 3 * u ∧ c.val = 0) ∨
          (a.val = 3 * u ∧ b.val = 0 ∧ c.val = 5 * u) ∨
          (a.val = 0 ∧ b.val = 5 * u ∧ c.val = 3 * u) := by
        intro a b c hab
        clear p1 p2 p3
        rw [Finset.mem_inter, hmem_1a, hmem_1b] at hab
        simp only [mem_Fam1a0_iff hn, mem_Fam1b0_lin hn, h4n, true_and] at hab
        rcases hab with ⟨ha, hb⟩
        have h1b_norm : ∀ x y z : Fin n,
            ((y.val = x.val + n / 4 ∧ z.val + n / 4 = 2 * x.val ∧ 4 * n < 12 * x.val ∧ 12 * x.val < 5 * n) ∨
             (y.val + n / 4 = x.val ∧ (z.val + n / 4 = 2 * x.val ∨ z.val + 5 * (n / 4) = 2 * x.val) ∧
              5 * n < 12 * x.val ∧ 12 * x.val < 10 * n ∧ 12 * x.val ≠ 7 * n ∧ 12 * x.val ≠ 8 * n)) →
            ((y.val = x.val + 2 * u ∧ z.val + 2 * u = 2 * x.val ∧ 32 * u < 12 * x.val ∧ 12 * x.val < 40 * u) ∨
             (y.val + 2 * u = x.val ∧ (z.val + 2 * u = 2 * x.val ∨ z.val + 10 * u = 2 * x.val) ∧
              40 * u < 12 * x.val ∧ 12 * x.val < 80 * u ∧ 12 * x.val ≠ 56 * u ∧ 12 * x.val ≠ 64 * u)) := by
          intro x y z h; rcases h with h | h <;> [left; right] <;> omega
        have hb' : ((b.val = a.val + 2 * u ∧ c.val + 2 * u = 2 * a.val ∧ 32 * u < 12 * a.val ∧ 12 * a.val < 40 * u) ∨
             (b.val + 2 * u = a.val ∧ (c.val + 2 * u = 2 * a.val ∨ c.val + 10 * u = 2 * a.val) ∧
              40 * u < 12 * a.val ∧ 12 * a.val < 80 * u ∧ 12 * a.val ≠ 56 * u ∧ 12 * a.val ≠ 64 * u)) ∨
            ((c.val = b.val + 2 * u ∧ a.val + 2 * u = 2 * b.val ∧ 32 * u < 12 * b.val ∧ 12 * b.val < 40 * u) ∨
             (c.val + 2 * u = b.val ∧ (a.val + 2 * u = 2 * b.val ∨ a.val + 10 * u = 2 * b.val) ∧
              40 * u < 12 * b.val ∧ 12 * b.val < 80 * u ∧ 12 * b.val ≠ 56 * u ∧ 12 * b.val ≠ 64 * u)) ∨
            ((a.val = c.val + 2 * u ∧ b.val + 2 * u = 2 * c.val ∧ 32 * u < 12 * c.val ∧ 12 * c.val < 40 * u) ∨
             (a.val + 2 * u = c.val ∧ (b.val + 2 * u = 2 * c.val ∨ b.val + 10 * u = 2 * c.val) ∧
              40 * u < 12 * c.val ∧ 12 * c.val < 80 * u ∧ 12 * c.val ≠ 56 * u ∧ 12 * c.val ≠ 64 * u)) := by
          rcases hb with h | h | h
          · exact Or.inl (h1b_norm a b c h)
          · exact Or.inr (Or.inl (h1b_norm b c a h))
          · exact Or.inr (Or.inr (h1b_norm c a b h))
        have h1a_norm : ∀ x y z : Fin n,
            ((z.val = 0 ∧ x.val + y.val = n ∧ 7 * n < 12 * x.val ∧ 12 * x.val < 8 * n) ∨
             (2 ∣ n ∧ 2 * z.val = n ∧ x.val + y.val = n ∧ 2 * n < 12 * x.val ∧ 12 * x.val < 7 * n ∧ 12 * x.val ≠ 5 * n)) →
            ((z.val = 0 ∧ x.val + y.val = 8 * u ∧ 56 * u < 12 * x.val ∧ 12 * x.val < 64 * u) ∨
             (2 * z.val = 8 * u ∧ x.val + y.val = 8 * u ∧ 16 * u < 12 * x.val ∧ 12 * x.val < 56 * u ∧ 12 * x.val ≠ 40 * u)) := by
          intro x y z h; rcases h with h | h <;> [left; right] <;> omega
        rcases ha with h1 | h1 | h1
        · rcases hfwd_1a_1b_8_one (h1a_norm a b c h1) hb' with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · have hb1 := hb'.elim (fun h => Or.inr (Or.inr h)) (fun h => h.elim Or.inl (fun h' => Or.inr (Or.inl h')))
          rcases hfwd_1a_1b_8_one (h1a_norm b c a h1) hb1 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact Or.inr (Or.inr (Or.inl ⟨h3, h1, h2⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h1, h2⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, h1, h2⟩)))))))
        · have hb2 := hb'.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim (fun h' => Or.inr (Or.inr h')) Or.inl)
          rcases hfwd_1a_1b_8_one (h1a_norm c a b h1) hb2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact Or.inr (Or.inl ⟨h2, h3, h1⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3, h1⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3, h1⟩)))))))
      let q1 : Fin n × Fin n × Fin n := (⟨3 * u, by omega⟩, ⟨5 * u, by omega⟩, ⟨4 * u, by omega⟩)
      let q2 : Fin n × Fin n × Fin n := (⟨5 * u, by omega⟩, ⟨4 * u, by omega⟩, ⟨3 * u, by omega⟩)
      let q3 : Fin n × Fin n × Fin n := (⟨4 * u, by omega⟩, ⟨3 * u, by omega⟩, ⟨5 * u, by omega⟩)
      let r1 : Fin n × Fin n × Fin n := (⟨5 * u, by omega⟩, ⟨3 * u, by omega⟩, ⟨0, by omega⟩)
      let r2 : Fin n × Fin n × Fin n := (⟨3 * u, by omega⟩, ⟨0, by omega⟩, ⟨5 * u, by omega⟩)
      let r3 : Fin n × Fin n × Fin n := (⟨0, by omega⟩, ⟨5 * u, by omega⟩, ⟨3 * u, by omega⟩)
      let L : List (Fin n × Fin n × Fin n) := [p1, p2, p3, q1, q2, q3, r1, r2, r3]
      have hEq : Fam1aSet n ∩ Fam1bSet n = L.toFinset := by
        ext ⟨a, b, c⟩
        constructor
        · intro hab
          have h9 := hfwd8 a b c hab
          simp only [List.mem_toFinset, L, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq, Fin.ext_iff, p1, p2, p3, q1, q2, q3, r1, r2, r3]
          rcases h9 with h | h | h | h | h | h | h | h | h <;>
            first | (left; omega) | (right; left; omega) | (right; right; left; omega) |
                    (right; right; right; left; omega) | (right; right; right; right; left; omega) |
                    (right; right; right; right; right; left; omega) |
                    (right; right; right; right; right; right; left; omega) |
                    (right; right; right; right; right; right; right; left; omega) |
                    (right; right; right; right; right; right; right; right; omega)
        · intro hmem
          simp only [List.mem_toFinset, L, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq, Fin.ext_iff, p1, p2, p3, q1, q2, q3, r1, r2, r3] at hmem
          rw [Finset.mem_inter, hmem_1a, hmem_1b]
          simp only [mem_Fam1a0_iff hn, mem_Fam1b0_lin hn, h4n, true_and]
          rcases hmem with h | h | h | h | h | h | h | h | h <;> (try dsimp only at h)
          · exact ⟨Or.inl (Or.inr ⟨h2n, by omega, by omega, by omega, by omega, by omega⟩),
                   Or.inr (Or.inl (Or.inr ⟨by omega, Or.inr (by omega), by omega, by omega, by omega, by omega⟩))⟩
          · exact ⟨Or.inr (Or.inr (Or.inr ⟨h2n, by omega, by omega, by omega, by omega, by omega⟩)),
                   Or.inl (Or.inr ⟨by omega, Or.inr (by omega), by omega, by omega, by omega, by omega⟩)⟩
          · exact ⟨Or.inr (Or.inl (Or.inr ⟨h2n, by omega, by omega, by omega, by omega, by omega⟩)),
                   Or.inr (Or.inr (Or.inr ⟨by omega, Or.inr (by omega), by omega, by omega, by omega, by omega⟩))⟩
          · exact ⟨Or.inl (Or.inr ⟨h2n, by omega, by omega, by omega, by omega, by omega⟩),
                   Or.inl (Or.inl ⟨by omega, by omega, by omega, by omega⟩)⟩
          · exact ⟨Or.inr (Or.inr (Or.inr ⟨h2n, by omega, by omega, by omega, by omega, by omega⟩)),
                   Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))⟩
          · exact ⟨Or.inr (Or.inl (Or.inr ⟨h2n, by omega, by omega, by omega, by omega, by omega⟩)),
                   Or.inr (Or.inl (Or.inl ⟨by omega, by omega, by omega, by omega⟩))⟩
          · exact ⟨Or.inl (Or.inl ⟨by omega, by omega, by omega, by omega⟩),
                   Or.inl (Or.inr ⟨by omega, Or.inr (by omega), by omega, by omega, by omega, by omega⟩)⟩
          · exact ⟨Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)),
                   Or.inr (Or.inr (Or.inr ⟨by omega, Or.inr (by omega), by omega, by omega, by omega, by omega⟩))⟩
          · exact ⟨Or.inr (Or.inl (Or.inl ⟨by omega, by omega, by omega, by omega⟩)),
                   Or.inr (Or.inl (Or.inr ⟨by omega, Or.inr (by omega), by omega, by omega, by omega, by omega⟩))⟩
      have hnd : L.Nodup := by
        simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
          Prod.mk.injEq, Fin.ext_iff, p1, p2, p3, q1, q2, q3, r1, r2, r3, List.nodup_nil, and_true]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> (intro h; omega)
      rw [hEq, List.toFinset_card_of_nodup hnd]; rfl
    · rw [if_neg h8n, if_pos h4n]
      let L : List (Fin n × Fin n × Fin n) := [p1, p2, p3]
      have hEq : Fam1aSet n ∩ Fam1bSet n = L.toFinset := by
        ext ⟨a, b, c⟩
        simp only [Finset.mem_inter, hmem_1a, hmem_1b, mem_Fam1a0_iff hn, mem_Fam1b0_lin hn,
          h4n, true_and, List.mem_toFinset, L, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq, Fin.ext_iff, p1, p2, p3]
        constructor
        · rintro ⟨ha, hb⟩
          have hm_odd : m % 2 = 1 := by omega
          rcases ha with (h1 | h1) | (h1 | h1) | (h1 | h1) <;>
            rcases hb with (h2 | h2) | (h2 | h2) | (h2 | h2) <;>
            (try dsimp only at h1 h2 ⊢) <;> omega
        · rintro (h | h | h) <;> (try dsimp only at h)
          · exact ⟨Or.inl (Or.inr ⟨h2n, by omega, by omega, by omega, by omega, by omega⟩),
                   Or.inr (Or.inl (Or.inr ⟨by omega, Or.inr (by omega), by omega, by omega, by omega, by omega⟩))⟩
          · exact ⟨Or.inr (Or.inr (Or.inr ⟨h2n, by omega, by omega, by omega, by omega, by omega⟩)),
                   Or.inl (Or.inr ⟨by omega, Or.inr (by omega), by omega, by omega, by omega, by omega⟩)⟩
          · exact ⟨Or.inr (Or.inl (Or.inr ⟨h2n, by omega, by omega, by omega, by omega, by omega⟩)),
                   Or.inr (Or.inr (Or.inr ⟨by omega, Or.inr (by omega), by omega, by omega, by omega, by omega⟩))⟩
      have hnd : L.Nodup := by
        simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
          Prod.mk.injEq, Fin.ext_iff, p1, p2, p3, List.nodup_nil, and_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> (intro h; omega)
      rw [hEq, List.toFinset_card_of_nodup hnd]; rfl
  · have h8n : ¬ (8 ∣ n) := fun ⟨k, hk⟩ => h4n ⟨2 * k, by omega⟩
    rw [if_neg h8n, if_neg h4n]
    have hFb : Fam1bSet n = ∅ := by
      have h0 : (Fam1bSet n).card = 0 := by rw [Fam1bSet_card hn, if_neg h4n]
      exact Finset.card_eq_zero.mp h0
    rw [hFb, Finset.inter_empty, Finset.card_empty]

lemma Fam1a_inter_Fam2_card {n : ℕ} (hn : 3 ≤ n) :
    (Fam1aSet n ∩ Fam2Set n).card = if 6 ∣ n then 3 else 0 := by
  have hn0 : 0 < n := by omega
  have hmem_1a : ∀ t : Fin n × Fin n × Fin n, t ∈ Fam1aSet n ↔
      t ∈ Fam1a0Set n ∨ (t.2.1, t.2.2, t.1) ∈ Fam1a0Set n ∨ (t.2.2, t.1, t.2.1) ∈ Fam1a0Set n := by
    intro ⟨a, b, c⟩
    rw [Fam1aSet, Fam1a0Set, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, isFam1a, offTriple]; tauto
  split_ifs with h6n
  · set k := n / 6
    have hk6 : n = 6 * k := by omega
    have h2n : 2 ∣ n := ⟨3 * k, by omega⟩
    let p1 : Fin n × Fin n × Fin n := (⟨2 * k, by omega⟩, ⟨4 * k, by omega⟩, ⟨3 * k, by omega⟩)
    let p2 : Fin n × Fin n × Fin n := (⟨3 * k, by omega⟩, ⟨2 * k, by omega⟩, ⟨4 * k, by omega⟩)
    let p3 : Fin n × Fin n × Fin n := (⟨4 * k, by omega⟩, ⟨3 * k, by omega⟩, ⟨2 * k, by omega⟩)
    let L : List (Fin n × Fin n × Fin n) := [p1, p2, p3]
    have hEq : Fam1aSet n ∩ Fam2Set n = L.toFinset := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_inter, hmem_1a, mem_Fam1a0_iff hn, mem_Fam2_iff hn, h6n, true_and,
        List.mem_toFinset, L, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, Fin.ext_iff, p1, p2, p3]
      constructor
      · rintro ⟨ha, h2⟩
        rcases ha with (h1 | h1) | (h1 | h1) | (h1 | h1) <;>
          rcases h2 with h2 | h2 | h2 <;> (try dsimp at h1 h2 ⊢) <;> omega
      · rintro (h | h | h) <;> (try dsimp at h)
        · exact ⟨Or.inl (Or.inr ⟨h2n, by omega, by omega, by omega, by omega, by omega⟩), Or.inl (by omega)⟩
        · exact ⟨Or.inr (Or.inl (Or.inr ⟨h2n, by omega, by omega, by omega, by omega, by omega⟩)), Or.inr (Or.inl (by omega))⟩
        · exact ⟨Or.inr (Or.inr (Or.inr ⟨h2n, by omega, by omega, by omega, by omega, by omega⟩)), Or.inr (Or.inr (by omega))⟩
    have hnd : L.Nodup := by
      simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
        Prod.mk.injEq, Fin.ext_iff, p1, p2, p3, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> (intro h; omega)
    rw [hEq, List.toFinset_card_of_nodup hnd]; rfl
  · have hF2 : Fam2Set n = ∅ := Finset.card_eq_zero.mp (by rw [Fam2Set_card hn, if_neg h6n])
    rw [hF2, Finset.inter_empty, Finset.card_empty]

lemma Fam1b_disjoint_Fam2 {n : ℕ} (hn : 3 ≤ n) : Disjoint (Fam1bSet n) (Fam2Set n) := by
  have hmem_1b : ∀ t : Fin n × Fin n × Fin n, t ∈ Fam1bSet n ↔
      t ∈ Fam1b0Set n ∨ (t.2.1, t.2.2, t.1) ∈ Fam1b0Set n ∨ (t.2.2, t.1, t.2.1) ∈ Fam1b0Set n := by
    intro ⟨a, b, c⟩
    rw [Fam1bSet, Fam1b0Set, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, isFam1b, offTriple]; tauto
  rw [Finset.disjoint_left]
  intro ⟨a, b, c⟩ h1b h2
  rw [hmem_1b] at h1b
  simp only [mem_Fam1b0_lin hn] at h1b
  rw [mem_Fam2_iff hn] at h2
  rcases h2 with ⟨h6n, h2⟩
  rcases h1b with ⟨h4n, h1⟩ | ⟨h4n, h1⟩ | ⟨h4n, h1⟩ <;>
    (have hm4 : n = 4 * (n / 4) := by omega
     have hk6 : n = 6 * (n / 6) := by omega
     rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> (try dsimp at h1 h2) <;> omega)

/-- Exact cardinality of `SporSet n` and disjointness from `Fam1a ∪ Fam1b ∪ Fam2`. -/
private def spor48DisjB : Bool :=
  spor48List.all fun t =>
    Nat.gcd (Nat.gcd t.1 t.2.1) (Nat.gcd t.2.2 60) == 1 &&
    t.1 < 60 && t.2.1 < 60 && t.2.2 < 60 &&
    !((2 * t.2.2) % 60 == 0 && (2 * (t.1 + t.2.1)) % 60 == 0) &&
    !((2 * t.1) % 60 == 0 && (2 * (t.2.1 + t.2.2)) % 60 == 0) &&
    !((2 * t.2.1) % 60 == 0 && (2 * (t.2.2 + t.1)) % 60 == 0) &&
    !((2 * ((t.1 : ℤ) + t.2.1 - t.2.2)) % 60 == 0) &&
    !((2 * ((t.1 : ℤ) - t.2.1 + t.2.2)) % 60 == 0) &&
    !((2 * (-(t.1 : ℤ) + t.2.1 + t.2.2)) % 60 == 0) &&
    !((6 * ((t.2.2 : ℤ) - t.2.1)) % 180 == 60 && (6 * ((t.2.2 : ℤ) - t.1)) % 180 == 120) &&
    !((6 * ((t.2.2 : ℤ) - t.2.1)) % 180 == 120 && (6 * ((t.2.2 : ℤ) - t.1)) % 180 == 60)

private lemma spor48DisjB_eq_true : spor48DisjB = true := by decide

lemma offsideCross_scale {n m j0 j1 : ℕ} (hm : 0 < m) :
    offsideCross (n * m) (j0 * m) (j1 * m) ↔ offsideCross n j0 j1 := by
  unfold offsideCross
  have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
  have hmod : ∀ x : ℤ, (x * (m : ℤ)) % (12 * (n : ℤ) * (m : ℤ)) = (x % (12 * (n : ℤ))) * (m : ℤ) := by
    intro x
    rw [mul_comm x (m : ℤ), mul_comm (12 * (n : ℤ)) (m : ℤ), Int.mul_emod_mul_of_pos _ _ hmZ, mul_comm]
  have hA : (12 * ((j0 * m : ℕ) : ℤ) - 5 * ((n * m : ℕ) : ℤ)) % (12 * ((n * m : ℕ) : ℤ)) =
      ((12 * (j0 : ℤ) - 5 * (n : ℤ)) % (12 * (n : ℤ))) * (m : ℤ) := by
    push_cast; rw [show 12 * ((j0 : ℤ) * m) - 5 * ((n : ℤ) * m) = (12 * (j0 : ℤ) - 5 * n) * m by ring,
      show 12 * ((n : ℤ) * m) = 12 * (n : ℤ) * m by ring, hmod]
  have hB : (12 * ((j1 * m : ℕ) : ℤ) - ((n * m : ℕ) : ℤ)) % (12 * ((n * m : ℕ) : ℤ)) =
      ((12 * (j1 : ℤ) - (n : ℤ)) % (12 * (n : ℤ))) * (m : ℤ) := by
    push_cast; rw [show 12 * ((j1 : ℤ) * m) - ((n : ℤ) * m) = (12 * (j1 : ℤ) - n) * m by ring,
      show 12 * ((n : ℤ) * m) = 12 * (n : ℤ) * m by ring, hmod]
  have hD : (4 * ((n * m : ℕ) : ℤ) + 12 * (((j1 * m : ℕ) : ℤ) - ((j0 * m : ℕ) : ℤ))) % (12 * ((n * m : ℕ) : ℤ)) =
      ((4 * (n : ℤ) + 12 * ((j1 : ℤ) - (j0 : ℤ))) % (12 * (n : ℤ))) * (m : ℤ) := by
    push_cast; rw [show 4 * ((n : ℤ) * m) + 12 * ((j1 : ℤ) * m - (j0 : ℤ) * m) = (4 * (n : ℤ) + 12 * ((j1 : ℤ) - j0)) * m by ring,
      show 12 * ((n : ℤ) * m) = 12 * (n : ℤ) * m by ring, hmod]
  dsimp only
  rw [hA, hB, hD]
  have hne : ∀ a b : ℕ, a * m ≠ b * m ↔ a ≠ b := fun a b => not_congr (mul_left_inj' hm.ne')
  have hmul_lt : ∀ x y : ℤ, x * (m : ℤ) < y * (m : ℤ) ↔ x < y := fun x y =>
    ⟨fun h => lt_of_mul_lt_mul_right h (le_of_lt hmZ), fun h => mul_lt_mul_of_pos_right h hmZ⟩
  have hmul_pos : ∀ x : ℤ, 0 < x * (m : ℤ) ↔ 0 < x := fun x => by simpa using hmul_lt 0 x
  push_cast
  simp only [show 12 * (j0 * m) = (12 * j0) * m by ring, show 5 * (n * m) = (5 * n) * m by ring,
    show 7 * (n * m) = (7 * n) * m by ring, show 12 * (j1 * m) = (12 * j1) * m by ring, hne,
    show 6 * ((n : ℤ) * m) = (6 * (n : ℤ)) * m by ring, show 12 * ((n : ℤ) * m) = (12 * (n : ℤ)) * m by ring,
    hmul_lt, hmul_pos]

lemma SporSet_card_and_disj {n : ℕ} (hn : 3 ≤ n)
    (hspor_sound : ∀ t ∈ spor48List, t.1 < 60 ∧ t.2.1 < 60 ∧ t.2.2 < 60 ∧
      offsideCross 60 t.1 t.2.1 ∧ offsideCross 60 t.2.1 t.2.2 ∧ offsideCross 60 t.2.2 t.1) :
    (SporSet n).card = (if 60 ∣ n then 48 else 0) ∧
    Disjoint (SporSet n) (Fam1aSet n ∪ Fam1bSet n ∪ Fam2Set n) := by
  have hn0 : 0 < n := by omega
  have h60_of_spor : ∀ j0 j1 j2 : ℕ, isSpor n j0 j1 j2 →
      60 ∣ n ∧ ∃ t ∈ spor48List, j0 = t.1 * (n / 60) ∧ j1 = t.2.1 * (n / 60) ∧ j2 = t.2.2 * (n / 60) := by
    rintro j0 j1 j2 ⟨t, ht, h0, h1, h2⟩
    have hdisj := List.all_eq_true.mp spor48DisjB_eq_true t ht
    simp only [Bool.and_eq_true, beq_iff_eq] at hdisj
    have hgcd : Nat.gcd (Nat.gcd t.1 t.2.1) (Nat.gcd t.2.2 60) = 1 := hdisj.1.1.1.1.1.1.1.1.1.1.1
    have hd60 : 60 ∣ n := by
      have d0 : 60 ∣ t.1 * n := ⟨j0, by omega⟩
      have d1 : 60 ∣ t.2.1 * n := ⟨j1, by omega⟩
      have d2 : 60 ∣ t.2.2 * n := ⟨j2, by omega⟩
      have d3 : 60 ∣ 60 * n := ⟨n, rfl⟩
      have d01 : 60 ∣ Nat.gcd t.1 t.2.1 * n := by
        rw [← Nat.gcd_mul_right]; exact Nat.dvd_gcd d0 d1
      have d23 : 60 ∣ Nat.gcd t.2.2 60 * n := by
        rw [← Nat.gcd_mul_right]; exact Nat.dvd_gcd d2 d3
      have dall : 60 ∣ Nat.gcd (Nat.gcd t.1 t.2.1) (Nat.gcd t.2.2 60) * n := by
        rw [← Nat.gcd_mul_right]; exact Nat.dvd_gcd d01 d23
      rw [hgcd, one_mul] at dall; exact dall
    have hns : n = 60 * (n / 60) := by omega
    exact ⟨hd60, t, ht, by nlinarith, by nlinarith, by nlinarith⟩
  constructor
  · split_ifs with h60
    · set s := n / 60
      have hs0 : 0 < s := by omega
      have hns : n = 60 * s := by omega
      have hbij : (SporSet n).card = spor48List.toFinset.card := by
        refine Finset.card_bij (fun p _ => (p.1.val / s, p.2.1.val / s, p.2.2.val / s)) ?_ ?_ ?_
        · intro p hp
          obtain ⟨_, t, ht, h0, h1, h2⟩ := h60_of_spor p.1.val p.2.1.val p.2.2.val (Finset.mem_filter.mp hp).2.2
          rw [h0, h1, h2, Nat.mul_div_cancel _ hs0, Nat.mul_div_cancel _ hs0, Nat.mul_div_cancel _ hs0]
          exact List.mem_toFinset.mpr ht
        · intro a ha b hb heq
          obtain ⟨_, ta, _, ha0, ha1, ha2⟩ := h60_of_spor a.1.val a.2.1.val a.2.2.val (Finset.mem_filter.mp ha).2.2
          obtain ⟨_, tb, _, hb0, hb1, hb2⟩ := h60_of_spor b.1.val b.2.1.val b.2.2.val (Finset.mem_filter.mp hb).2.2
          rcases Prod.mk.inj heq with ⟨e0, e12⟩; rcases Prod.mk.inj e12 with ⟨e1, e2⟩
          rw [ha0, hb0, Nat.mul_div_cancel _ hs0, Nat.mul_div_cancel _ hs0] at e0
          rw [ha1, hb1, Nat.mul_div_cancel _ hs0, Nat.mul_div_cancel _ hs0] at e1
          rw [ha2, hb2, Nat.mul_div_cancel _ hs0, Nat.mul_div_cancel _ hs0] at e2
          exact Prod.ext (Fin.ext (by rw [ha0, hb0, e0]))
            (Prod.ext (Fin.ext (by rw [ha1, hb1, e1])) (Fin.ext (by rw [ha2, hb2, e2])))
        · intro t ht
          have htm := List.mem_toFinset.mp ht
          have hsd := hspor_sound t htm
          have hlt0 : t.1 * s < n := by rw [hns]; exact Nat.mul_lt_mul_of_pos_right hsd.1 hs0
          have hlt1 : t.2.1 * s < n := by rw [hns]; exact Nat.mul_lt_mul_of_pos_right hsd.2.1 hs0
          have hlt2 : t.2.2 * s < n := by rw [hns]; exact Nat.mul_lt_mul_of_pos_right hsd.2.2.1 hs0
          refine ⟨(⟨t.1 * s, hlt0⟩, ⟨t.2.1 * s, hlt1⟩, ⟨t.2.2 * s, hlt2⟩), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_⟩, t, htm, by nlinarith, by nlinarith, by nlinarith⟩
            · dsimp only; rw [hns]; exact (offsideCross_scale hs0).mpr hsd.2.2.2.1
            · dsimp only; rw [hns]; exact (offsideCross_scale hs0).mpr hsd.2.2.2.2.1
            · dsimp only; rw [hns]; exact (offsideCross_scale hs0).mpr hsd.2.2.2.2.2
          · dsimp only
            rw [Nat.mul_div_cancel _ hs0, Nat.mul_div_cancel _ hs0, Nat.mul_div_cancel _ hs0]
      rw [hbij, List.toFinset_card_of_nodup (by decide : spor48List.Nodup)]
      decide
    · have hemp : SporSet n = ∅ := by
        ext p; simp only [SporSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; exact h60 (h60_of_spor _ _ _ h.2).1
      rw [hemp, Finset.card_empty]
  · rw [Finset.disjoint_left]
    intro p hpS hpR
    obtain ⟨h60, t, ht, h0, h1, h2⟩ := h60_of_spor p.1.val p.2.1.val p.2.2.val (Finset.mem_filter.mp hpS).2.2
    set s := n / 60
    have hs0 : 0 < s := by omega
    have hns : n = 60 * s := by omega
    have hdisj := List.all_eq_true.mp spor48DisjB_eq_true t ht
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_iff_eq, beq_eq_false_iff_ne] at hdisj
    rw [Finset.mem_union, Finset.mem_union, Fam1aSet, Fam1bSet, Fam2Set,
        Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hpR
    simp only [Finset.mem_univ, true_and, isFam1a, isFam1a0, isFam1b, isFam1b0, isFam2] at hpR
    have hmod_mul_nat : ∀ a : ℕ, (a * s) % (60 * s) = 0 ↔ a % 60 = 0 := fun a => by
      rw [Nat.mul_mod_mul_right]; exact mul_eq_zero_iff_right hs0.ne'
    have hmod_mul_int : ∀ a : ℤ, ∀ M : ℤ, (a * (s : ℤ)) % (M * (s : ℤ)) = (a % M) * (s : ℤ) := fun a M => by
      rw [mul_comm a (s : ℤ), mul_comm M (s : ℤ), Int.mul_emod_mul_of_pos _ _ (Nat.cast_pos.mpr hs0), mul_comm]
    have hmsZ : (s : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hs0.ne'
    rcases hpR with ((⟨_, ha | hb | hc⟩) | (⟨_, ha | hb | hc⟩)) | ⟨_, h2a | h2b⟩
    · rw [h0, h1, h2, hns] at ha
      have e1 : (2 * t.2.2) % 60 = 0 := (hmod_mul_nat _).mp (by convert ha.1 using 2; ring)
      have e2 : (2 * (t.1 + t.2.1)) % 60 = 0 := (hmod_mul_nat _).mp (by convert ha.2 using 2; ring)
      rcases hdisj.1.1.1.1.1.1.1.2 with h | h <;> exact h (by assumption)
    · rw [h0, h1, h2, hns] at hb
      have e1 : (2 * t.1) % 60 = 0 := (hmod_mul_nat _).mp (by convert hb.1 using 2; ring)
      have e2 : (2 * (t.2.1 + t.2.2)) % 60 = 0 := (hmod_mul_nat _).mp (by convert hb.2 using 2; ring)
      rcases hdisj.1.1.1.1.1.1.2 with h | h <;> exact h (by assumption)
    · rw [h0, h1, h2, hns] at hc
      have e1 : (2 * t.2.1) % 60 = 0 := (hmod_mul_nat _).mp (by convert hc.1 using 2; ring)
      have e2 : (2 * (t.2.2 + t.1)) % 60 = 0 := (hmod_mul_nat _).mp (by convert hc.2 using 2; ring)
      rcases hdisj.1.1.1.1.1.2 with h | h <;> exact h (by assumption)
    · have h0Z : (p.1.val : ℤ) = (t.1 : ℤ) * s := by exact_mod_cast h0
      have h1Z : (p.2.1.val : ℤ) = (t.2.1 : ℤ) * s := by exact_mod_cast h1
      have h2Z : (p.2.2.val : ℤ) = (t.2.2 : ℤ) * s := by exact_mod_cast h2
      have hnZ : (n : ℤ) = 60 * s := by exact_mod_cast hns
      have he := ha.1; rw [h0Z, h1Z, h2Z, hnZ] at he
      rw [show 2 * ((t.1 : ℤ) * s + (t.2.1 : ℤ) * s - (t.2.2 : ℤ) * s) = (2 * ((t.1 : ℤ) + t.2.1 - t.2.2)) * s by ring,
        hmod_mul_int] at he
      exact hdisj.1.1.1.1.2 (mul_eq_zero_iff_right hmsZ |>.mp he)
    · have h0Z : (p.1.val : ℤ) = (t.1 : ℤ) * s := by exact_mod_cast h0
      have h1Z : (p.2.1.val : ℤ) = (t.2.1 : ℤ) * s := by exact_mod_cast h1
      have h2Z : (p.2.2.val : ℤ) = (t.2.2 : ℤ) * s := by exact_mod_cast h2
      have hnZ : (n : ℤ) = 60 * s := by exact_mod_cast hns
      have he := hb.1; rw [h0Z, h1Z, h2Z, hnZ] at he
      rw [show 2 * ((t.2.1 : ℤ) * s + (t.2.2 : ℤ) * s - (t.1 : ℤ) * s) = (2 * (-(t.1 : ℤ) + t.2.1 + t.2.2)) * s by ring,
        hmod_mul_int] at he
      exact hdisj.1.1.2 (mul_eq_zero_iff_right hmsZ |>.mp he)
    · have h0Z : (p.1.val : ℤ) = (t.1 : ℤ) * s := by exact_mod_cast h0
      have h1Z : (p.2.1.val : ℤ) = (t.2.1 : ℤ) * s := by exact_mod_cast h1
      have h2Z : (p.2.2.val : ℤ) = (t.2.2 : ℤ) * s := by exact_mod_cast h2
      have hnZ : (n : ℤ) = 60 * s := by exact_mod_cast hns
      have he := hc.1; rw [h0Z, h1Z, h2Z, hnZ] at he
      rw [show 2 * ((t.2.2 : ℤ) * s + (t.1 : ℤ) * s - (t.2.1 : ℤ) * s) = (2 * ((t.1 : ℤ) - t.2.1 + t.2.2)) * s by ring,
        hmod_mul_int] at he
      exact hdisj.1.1.1.2 (mul_eq_zero_iff_right hmsZ |>.mp he)
    · have h0Z : (p.1.val : ℤ) = (t.1 : ℤ) * s := by exact_mod_cast h0
      have h1Z : (p.2.1.val : ℤ) = (t.2.1 : ℤ) * s := by exact_mod_cast h1
      have h2Z : (p.2.2.val : ℤ) = (t.2.2 : ℤ) * s := by exact_mod_cast h2
      have hnZ : (n : ℤ) = 60 * s := by exact_mod_cast hns
      rw [h0Z, h1Z, h2Z, hnZ] at h2a
      have e1 : (6 * ((t.2.2 : ℤ) - t.2.1)) % 180 = 60 := by
        have := h2a.1
        rw [show 6 * ((t.2.2 : ℤ) * s - (t.2.1 : ℤ) * s) = (6 * ((t.2.2 : ℤ) - t.2.1)) * s by ring,
          show 3 * (60 * (s : ℤ)) = 180 * s by ring, hmod_mul_int] at this
        exact mul_right_cancel₀ hmsZ this
      have e2 : (6 * ((t.2.2 : ℤ) - t.1)) % 180 = 120 := by
        have := h2a.2
        rw [show 6 * ((t.2.2 : ℤ) * s - (t.1 : ℤ) * s) = (6 * ((t.2.2 : ℤ) - t.1)) * s by ring,
          show 3 * (60 * (s : ℤ)) = 180 * s by ring, show 2 * (60 * (s : ℤ)) = 120 * s by ring, hmod_mul_int] at this
        exact mul_right_cancel₀ hmsZ this
      rcases hdisj.1.2 with h | h <;> exact h (by assumption)
    · have h0Z : (p.1.val : ℤ) = (t.1 : ℤ) * s := by exact_mod_cast h0
      have h1Z : (p.2.1.val : ℤ) = (t.2.1 : ℤ) * s := by exact_mod_cast h1
      have h2Z : (p.2.2.val : ℤ) = (t.2.2 : ℤ) * s := by exact_mod_cast h2
      have hnZ : (n : ℤ) = 60 * s := by exact_mod_cast hns
      rw [h0Z, h1Z, h2Z, hnZ] at h2b
      have e1 : (6 * ((t.2.2 : ℤ) - t.2.1)) % 180 = 120 := by
        have := h2b.1
        rw [show 6 * ((t.2.2 : ℤ) * s - (t.2.1 : ℤ) * s) = (6 * ((t.2.2 : ℤ) - t.2.1)) * s by ring,
          show 3 * (60 * (s : ℤ)) = 180 * s by ring, show 2 * (60 * (s : ℤ)) = 120 * s by ring, hmod_mul_int] at this
        exact mul_right_cancel₀ hmsZ this
      have e2 : (6 * ((t.2.2 : ℤ) - t.1)) % 180 = 60 := by
        have := h2b.2
        rw [show 6 * ((t.2.2 : ℤ) * s - (t.1 : ℤ) * s) = (6 * ((t.2.2 : ℤ) - t.1)) * s by ring,
          show 3 * (60 * (s : ℤ)) = 180 * s by ring, hmod_mul_int] at this
        exact mul_right_cancel₀ hmsZ this
      rcases hdisj.2 with h | h <;> exact h (by assumption)

/-- Combined cardinality of `Fam1a ∪ Fam1b ∪ Fam2 ∪ Spor`. -/
theorem unionFams_card {n : ℕ} (hn : 3 ≤ n)
    (hspor_sound : ∀ t ∈ spor48List, t.1 < 60 ∧ t.2.1 < 60 ∧ t.2.2 < 60 ∧
      offsideCross 60 t.1 t.2.1 ∧ offsideCross 60 t.2.1 t.2.2 ∧ offsideCross 60 t.2.2 t.1) :
    ((Fam1aSet n ∪ Fam1bSet n ∪ Fam2Set n ∪ SporSet n).card : ℤ) =
      ((Fam1aSet n).card : ℤ) + ((Fam1bSet n).card : ℤ) + ((Fam2Set n).card : ℤ) -
      (if 8 ∣ n then 9 else if 4 ∣ n then 3 else 0) -
      (if 6 ∣ n then 3 else 0) +
      (if 60 ∣ n then 48 else 0) := by
  obtain ⟨hSc, hSd⟩ := SporSet_card_and_disj hn hspor_sound
  have hd1b2 := Fam1b_disjoint_Fam2 hn
  have huS : (Fam1aSet n ∪ Fam1bSet n ∪ Fam2Set n ∪ SporSet n).card =
      (Fam1aSet n ∪ Fam1bSet n ∪ Fam2Set n).card + (SporSet n).card :=
    Finset.card_union_of_disjoint hSd.symm
  have h12 : ((Fam1aSet n ∪ Fam1bSet n) ∩ Fam2Set n) = Fam1aSet n ∩ Fam2Set n := by
    rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hd1b2, Finset.union_empty]
  have hu2 := Finset.card_union_add_card_inter (Fam1aSet n ∪ Fam1bSet n) (Fam2Set n)
  have hu1 := Finset.card_union_add_card_inter (Fam1aSet n) (Fam1bSet n)
  rw [h12, Fam1a_inter_Fam2_card hn] at hu2
  rw [Fam1a_inter_Fam1b_card hn] at hu1
  have hScZ : ((SporSet n).card : ℤ) = if 60 ∣ n then 48 else 0 := by rw [hSc]; split_ifs <;> rfl
  have huSZ : ((Fam1aSet n ∪ Fam1bSet n ∪ Fam2Set n ∪ SporSet n).card : ℤ) =
      ((Fam1aSet n ∪ Fam1bSet n ∪ Fam2Set n).card : ℤ) + ((SporSet n).card : ℤ) := by exact_mod_cast huS
  have hu2Z : ((Fam1aSet n ∪ Fam1bSet n ∪ Fam2Set n).card : ℤ) + (if 6 ∣ n then 3 else 0) =
      ((Fam1aSet n ∪ Fam1bSet n).card : ℤ) + ((Fam2Set n).card : ℤ) := by
    have hz : ((Fam1aSet n ∪ Fam1bSet n ∪ Fam2Set n).card : ℤ) + (((if 6 ∣ n then 3 else 0 : ℕ) : ℤ)) =
        ((Fam1aSet n ∪ Fam1bSet n).card : ℤ) + ((Fam2Set n).card : ℤ) := by exact_mod_cast hu2
    split_ifs at hz ⊢ <;> simpa using hz
  have hu1Z : ((Fam1aSet n ∪ Fam1bSet n).card : ℤ) + (if 8 ∣ n then 9 else if 4 ∣ n then 3 else 0) =
      ((Fam1aSet n).card : ℤ) + ((Fam1bSet n).card : ℤ) := by
    have hz : ((Fam1aSet n ∪ Fam1bSet n).card : ℤ) + (((if 8 ∣ n then 9 else if 4 ∣ n then 3 else 0 : ℕ) : ℤ)) =
        ((Fam1aSet n).card : ℤ) + ((Fam1bSet n).card : ℤ) := by exact_mod_cast hu1
    split_ifs at hz ⊢ <;> simpa using hz
  linarith

/-! ### Part 3D: Uniform `Fin 120` polynomial verification of all 13 quadratic rows & recurrence (H8) -/

def countIoo12R (r L R : ℕ) : ℤ :=
  (((R * r + 11) / 12 : ℕ) : ℤ) - (((L * r) / 12 : ℕ) : ℤ) - 1

def p01Q (r : ℕ) : ℤ × ℤ :=
  match r % 12 with
  | 0 => (-1040, -104 * ((r / 12 : ℕ) : ℤ) + 20)
  | 1 | 11 => (0, -1)
  | 2 | 4 | 8 | 10 => (0, 0)
  | 3 | 9 => (-240, -2 * (r : ℤ) + 1)
  | 5 | 7 => (0, 3)
  | 6 => (-240, -2 * (r : ℤ))
  | _ => (0, 0)

def totalVLin (r : ℕ) : ℤ :=
  let bndQ : ℤ := 360
  let sideQ : ℤ := if r % 12 = 0 then 60 else 0
  let pL : ℤ := (p01Q r).1
  let f1a0Q : ℤ := 10 + if r % 2 = 0 then 50 else 0
  let f1aQ : ℤ := 3 * f1a0Q
  let f1bQ : ℤ := if r % 4 = 0 then 180 else 0
  let f2Q : ℤ := if r % 6 = 0 then 60 else 0
  4 * bndQ + 720 * (r : ℤ) + 3 * pL + 4 * sideQ - 8 * (f1aQ + f1bQ + f2Q)

def totalVConst (r : ℕ) : ℤ :=
  let bnd0 : ℤ := 3 * (r : ℤ) - if r % 12 = 0 then 6 else 0
  let side0 : ℤ := if r % 12 = 0 then 3 * (((r / 6 : ℕ) : ℤ) - 1) else 0
  let pC : ℤ := (p01Q r).2
  let f1a0_0 : ℤ := countIoo12R r 7 8 +
    if r % 2 = 0 then countIoo12R r 2 7 - (if r % 12 = 0 then 1 else 0) else 0
  let f1a0 : ℤ := 3 * f1a0_0 - if r % 2 = 0 then 2 else 0
  let f1b0_0 : ℤ := if r % 4 = 0 then
    countIoo12R r 4 5 + countIoo12R r 5 10 - (if r % 12 = 0 then 1 else 0) - (if r % 3 = 0 then 1 else 0)
    else 0
  let f1b0 : ℤ := if r % 4 = 0 then 3 * f1b0_0 - 3 else 0
  let f2_0 : ℤ := if r % 6 = 0 then 3 * countIoo12R r 3 5 else 0
  let ov1a1b : ℤ := if r % 8 = 0 then 9 else if r % 4 = 0 then 3 else 0
  let ov1a2 : ℤ := if r % 6 = 0 then 3 else 0
  let spor0 : ℤ := if r % 60 = 0 then 48 else 0
  4 * bnd0 + 12 + 3 * (r : ℤ) ^ 2 + 3 * pC + 4 * side0 -
    8 * (f1a0 + f1b0 + f2_0 - ov1a1b - ov1a2 + spor0)

def checkRowsMatchB : Bool :=
  (List.range 120).all fun r =>
    OMA.S_oeis_a338123.quadraticRows.all fun row =>
      if !(row.residues.elem (r % row.modulus)) then true else
      totalVLin r == 720 * (r : ℤ) + 120 * row.linear &&
      totalVConst r == 3 * (r : ℤ) ^ 2 + row.linear * (r : ℤ) + row.constant

lemma checkRowsMatchB_eq_true : checkRowsMatchB = true := by decide

def rowLinear120 (r : ℕ) : ℤ :=
  match OMA.S_oeis_a338123.quadraticRows.find? (fun row => row.residues.elem (r % row.modulus)) with
  | some row => row.linear
  | none => 0

def rowConst120 (r : ℕ) : ℤ :=
  match OMA.S_oeis_a338123.quadraticRows.find? (fun row => row.residues.elem (r % row.modulus)) with
  | some row => row.constant
  | none => 0

def checkRecurrenceB : Bool :=
  (List.range 120).all fun r =>
    let r4 := (r + 116) % 120
    let r12 := (r + 108) % 120
    let r16 := (r + 104) % 120
    let r60 := (r + 60) % 120
    let r64 := (r + 56) % 120
    let r72 := (r + 48) % 120
    let r76 := (r + 44) % 120
    let b0 := rowLinear120 r
    let b4 := rowLinear120 r4
    let b12 := rowLinear120 r12
    let b16 := rowLinear120 r16
    let b60 := rowLinear120 r60
    let b64 := rowLinear120 r64
    let b72 := rowLinear120 r72
    let b76 := rowLinear120 r76
    let c0 := rowConst120 r
    let c4 := rowConst120 r4
    let c12 := rowConst120 r12
    let c16 := rowConst120 r16
    let c60 := rowConst120 r60
    let c64 := rowConst120 r64
    let c72 := rowConst120 r72
    let c76 := rowConst120 r76
    -- Check linear coefficient in n of 4*(a n - RHS):
    -- 4*a(n-d) = 3*(n-d)^2 + b_d*(n-d) + c_d = 3*n^2 + (b_d - 6*d)*n + (3*d^2 - b_d*d + c_d)
    (b0 == -(b4 - 24) + (b12 - 72) + (b16 - 96) + (b60 - 360) + (b64 - 384) - (b72 - 432) - (b76 - 456)) &&
    (c0 == 8640 - (48 - 4 * b4 + c4) + (432 - 12 * b12 + c12) + (768 - 16 * b16 + c16) +
      (10800 - 60 * b60 + c60) + (12288 - 64 * b64 + c64) - (15552 - 72 * b72 + c72) - (17328 - 76 * b76 + c76)) &&
    OMA.S_oeis_a338123.quadraticRows.any (fun row => row.residues.elem (r % row.modulus)) &&
    (totalVLin r == 720 * (r : ℤ) + 120 * b0) &&
    (totalVConst r == 3 * (r : ℤ) ^ 2 + b0 * (r : ℤ) + c0)

lemma checkRecurrenceB_eq_true : checkRecurrenceB = true := by decide


end A338123Fams

namespace A338123Class
open OMA.S_oeis_a338123 A338123Geom A338123P01 A338123Spor A338123Fams

/-! ### Part 3C-2: Classification of all concurrent off-side triples -/

/-- An off-side crossing excludes `12*j0 = 5n, 7n, 11n` and `12*j1 = n, 5n, 7n`. -/
lemma offsideCross_ne_1_5_7_11 {n j0 j1 j2 : ℕ} (hn : 0 < n)
    (hj0 : j0 < n) (hj1 : j1 < n) (hj2 : j2 < n)
    (ht : offTriple n j0 j1 j2) :
    (12 * j0 ≠ n ∧ 12 * j0 ≠ 5 * n ∧ 12 * j0 ≠ 7 * n ∧ 12 * j0 ≠ 11 * n) ∧
    (12 * j1 ≠ n ∧ 12 * j1 ≠ 5 * n ∧ 12 * j1 ≠ 7 * n ∧ 12 * j1 ≠ 11 * n) ∧
    (12 * j2 ≠ n ∧ 12 * j2 ≠ 5 * n ∧ 12 * j2 ≠ 7 * n ∧ 12 * j2 ≠ 11 * n) := by
  have hone : ∀ x y : ℕ, x < n → y < n → offsideCross n x y →
      12 * x ≠ 5 * n ∧ 12 * x ≠ 7 * n ∧ 12 * x ≠ 11 * n ∧ 12 * y ≠ n ∧ 12 * y ≠ 5 * n ∧ 12 * y ≠ 7 * n := by
    intro x y hx hy h
    rcases h with ⟨h5x, h7x, h5y, h7y, hAB⟩
    refine ⟨h5x, h7x, ?_, ?_, h5y, h7y⟩
    · intro h11
      have hA : (12 * (x : ℤ) - 5 * (n : ℤ)) % (12 * (n : ℤ)) = 6 * (n : ℤ) := by
        rw [show 12 * (x : ℤ) - 5 * (n : ℤ) = 6 * (n : ℤ) by omega]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      dsimp only at hAB; rw [hA] at hAB; omega
    · intro h1
      have hB : (12 * (y : ℤ) - (n : ℤ)) % (12 * (n : ℤ)) = 0 := by
        rw [show 12 * (y : ℤ) - (n : ℤ) = 0 by omega]; simp
      dsimp only at hAB; rw [hB] at hAB; omega
  have h01 := hone j0 j1 hj0 hj1 ht.1
  have h12 := hone j1 j2 hj1 hj2 ht.2.1
  have h20 := hone j2 j0 hj2 hj0 ht.2.2
  exact ⟨⟨h20.2.2.2.1, h01.1, h01.2.1, h01.2.2.1⟩,
         ⟨h01.2.2.2.1, h12.1, h12.2.1, h12.2.2.1⟩,
         ⟨h12.2.2.2.1, h20.1, h20.2.1, h20.2.2.1⟩⟩

/-- Helper: `sin(2π x / n) = 0 ↔ n ∣ 2 * x`. -/
lemma sin_two_pi_div_eq_zero_iff {n : ℕ} (hn : 0 < n) (x : ℤ) :
    Real.sin (2 * Real.pi * (x : ℝ) / (n : ℝ)) = 0 ↔ (n : ℤ) ∣ 2 * x := by
  rw [Real.sin_eq_zero_iff]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · rintro ⟨k, hk⟩
    have h1 : (k : ℝ) * (n : ℝ) = 2 * (x : ℝ) := by
      have := congrArg (· * (n : ℝ)) hk; field_simp [hnR] at this; linarith
    have h2 : (k : ℤ) * (n : ℤ) = 2 * x := by exact_mod_cast h1
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2 : 2 * (x : ℝ) = (n : ℝ) * (k : ℝ) := by exact_mod_cast hk
    field_simp [hnR]; linarith

/-- Helper: `sin(2π u / n) + sin(2π v / n) = 0` iff `n ∣ u + v` or `(2*(u - v)) % (2*n) = n`. -/
lemma sin_add_sin_rat_eq_zero_iff {n : ℕ} (hn : 0 < n) (u v : ℤ) :
    Real.sin (2 * Real.pi * (u : ℝ) / (n : ℝ)) + Real.sin (2 * Real.pi * (v : ℝ) / (n : ℝ)) = 0 ↔
      (n : ℤ) ∣ u + v ∨ (2 * (u - v)) % (2 * (n : ℤ)) = (n : ℤ) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Real.sin_add_sin]
  have h1 : (2 * Real.pi * (u : ℝ) / (n : ℝ) + 2 * Real.pi * (v : ℝ) / (n : ℝ)) / 2 =
      Real.pi * ((u + v : ℤ) : ℝ) / (n : ℝ) := by push_cast; ring
  have h2 : (2 * Real.pi * (u : ℝ) / (n : ℝ) - 2 * Real.pi * (v : ℝ) / (n : ℝ)) / 2 =
      Real.pi * ((u - v : ℤ) : ℝ) / (n : ℝ) := by push_cast; ring
  rw [h1, h2]
  have hprod : 2 * Real.sin (Real.pi * ((u + v : ℤ) : ℝ) / (n : ℝ)) *
      Real.cos (Real.pi * ((u - v : ℤ) : ℝ) / (n : ℝ)) = 0 ↔
      Real.sin (Real.pi * ((u + v : ℤ) : ℝ) / (n : ℝ)) = 0 ∨
      Real.cos (Real.pi * ((u - v : ℤ) : ℝ) / (n : ℝ)) = 0 := by
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h2s | hc
      · exact Or.inl ((mul_eq_zero.mp h2s).resolve_left (by norm_num))
      · exact Or.inr hc
    · rintro (hs | hc)
      · rw [hs]; ring
      · rw [hc]; ring
  rw [hprod, Real.sin_eq_zero_iff, Real.cos_eq_zero_iff]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · left
      have h1' : (k : ℝ) * (n : ℝ) = ((u + v : ℤ) : ℝ) := by
        have := congrArg (· * (n : ℝ)) hk; field_simp [hnR] at this; linarith
      have h2' : (k : ℤ) * (n : ℤ) = u + v := by exact_mod_cast h1'
      exact ⟨k, by linarith⟩
    · right
      have h1' : (2 * (k : ℝ) + 1) * (n : ℝ) = 2 * ((u - v : ℤ) : ℝ) := by
        have := congrArg (· * (2 * (n : ℝ))) hk; field_simp [hnR] at this; linarith
      have h2' : (2 * k + 1) * (n : ℤ) = 2 * (u - v) := by exact_mod_cast h1'
      rw [← h2', show (2 * k + 1) * (n : ℤ) = (n : ℤ) + k * (2 * (n : ℤ)) by ring,
          Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  · rintro (⟨k, hk⟩ | hmod)
    · left; refine ⟨k, ?_⟩
      have hkR : ((u + v : ℤ) : ℝ) = (n : ℝ) * (k : ℝ) := by exact_mod_cast hk
      field_simp [hnR]; linarith
    · right
      set k := (2 * (u - v)) / (2 * (n : ℤ))
      have hk : 2 * (u - v) = (2 * k + 1) * (n : ℤ) := by
        have := Int.emod_add_mul_ediv (2 * (u - v)) (2 * (n : ℤ)); linarith
      refine ⟨k, ?_⟩
      have hkR : 2 * ((u - v : ℤ) : ℝ) = (2 * (k : ℝ) + 1) * (n : ℝ) := by exact_mod_cast hk
      field_simp [hnR]; linarith

/-- Case (i): one vanishing sine implies `isFam1a ∨ isFam1b`. -/
lemma case_i_implies_1a_or_1b {n j0 j1 j2 : ℕ} (hn : 0 < n)
    (hsum : Real.sin (2 * Real.pi * (((j0 : ℤ) + j1 - j2 : ℤ) : ℝ) / (n : ℝ)) +
            Real.sin (2 * Real.pi * (((j0 : ℤ) - j1 + j2 : ℤ) : ℝ) / (n : ℝ)) +
            Real.sin (2 * Real.pi * ((-(j0 : ℤ) + j1 + j2 : ℤ) : ℝ) / (n : ℝ)) = 0)
    (hdvd : (n : ℤ) ∣ 2 * ((j0 : ℤ) + j1 - j2) ∨
            (n : ℤ) ∣ 2 * ((j0 : ℤ) - j1 + j2) ∨
            (n : ℤ) ∣ 2 * (-(j0 : ℤ) + j1 + j2)) :
    isFam1a n j0 j1 j2 ∨ isFam1b n j0 j1 j2 := by
  have hone : ∀ (x y z : ℕ),
      Real.sin (2 * Real.pi * (((x : ℤ) + y - z : ℤ) : ℝ) / (n : ℝ)) +
      Real.sin (2 * Real.pi * (((x : ℤ) - y + z : ℤ) : ℝ) / (n : ℝ)) +
      Real.sin (2 * Real.pi * ((-(x : ℤ) + y + z : ℤ) : ℝ) / (n : ℝ)) = 0 →
      (n : ℤ) ∣ 2 * ((x : ℤ) + y - z) →
      isFam1a0 n x y z ∨ isFam1b0 n x y z := by
    intro x y z hs hd
    have h0 : Real.sin (2 * Real.pi * (((x : ℤ) + y - z : ℤ) : ℝ) / (n : ℝ)) = 0 :=
      (sin_two_pi_div_eq_zero_iff hn _).mpr hd
    have hbc : Real.sin (2 * Real.pi * (((x : ℤ) - y + z : ℤ) : ℝ) / (n : ℝ)) +
        Real.sin (2 * Real.pi * ((-(x : ℤ) + y + z : ℤ) : ℝ) / (n : ℝ)) = 0 := by linarith
    rcases (sin_add_sin_rat_eq_zero_iff hn _ _).mp hbc with hadd | hsub
    · left
      have h2z : (n : ℤ) ∣ 2 * (z : ℤ) := by
        convert hadd using 1; ring
      have h2xy : (n : ℤ) ∣ 2 * ((x : ℤ) + y) := by
        rcases hd with ⟨k1, hk1⟩; rcases h2z with ⟨k2, hk2⟩
        exact ⟨k1 + k2, by linarith⟩
      constructor
      · exact Nat.mod_eq_zero_of_dvd (by exact_mod_cast h2z)
      · exact Nat.mod_eq_zero_of_dvd (by exact_mod_cast h2xy)
    · right
      refine ⟨Int.emod_eq_zero_of_dvd hd, ?_⟩
      convert hsub using 2; ring
  rcases hdvd with h1 | h2 | h3
  · rcases hone j0 j1 j2 hsum h1 with ha | hb
    · exact Or.inl (Or.inl ha)
    · exact Or.inr (Or.inl hb)
  · have hsum' : Real.sin (2 * Real.pi * (((j2 : ℤ) + j0 - j1 : ℤ) : ℝ) / (n : ℝ)) +
        Real.sin (2 * Real.pi * (((j2 : ℤ) - j0 + j1 : ℤ) : ℝ) / (n : ℝ)) +
        Real.sin (2 * Real.pi * ((-(j2 : ℤ) + j0 + j1 : ℤ) : ℝ) / (n : ℝ)) = 0 := by
      have e1 : ((j2 : ℤ) + j0 - j1) = ((j0 : ℤ) - j1 + j2) := by ring
      have e2 : ((j2 : ℤ) - j0 + j1) = (-(j0 : ℤ) + j1 + j2) := by ring
      have e3 : (-(j2 : ℤ) + j0 + j1) = ((j0 : ℤ) + j1 - j2) := by ring
      rw [e1, e2, e3]; linarith
    have hd' : (n : ℤ) ∣ 2 * ((j2 : ℤ) + j0 - j1) := by convert h2 using 2; ring
    rcases hone j2 j0 j1 hsum' hd' with ha | hb
    · exact Or.inl (Or.inr (Or.inr ha))
    · exact Or.inr (Or.inr (Or.inr hb))
  · have hsum' : Real.sin (2 * Real.pi * (((j1 : ℤ) + j2 - j0 : ℤ) : ℝ) / (n : ℝ)) +
        Real.sin (2 * Real.pi * (((j1 : ℤ) - j2 + j0 : ℤ) : ℝ) / (n : ℝ)) +
        Real.sin (2 * Real.pi * ((-(j1 : ℤ) + j2 + j0 : ℤ) : ℝ) / (n : ℝ)) = 0 := by
      have e1 : ((j1 : ℤ) + j2 - j0) = (-(j0 : ℤ) + j1 + j2) := by ring
      have e2 : ((j1 : ℤ) - j2 + j0) = ((j0 : ℤ) + j1 - j2) := by ring
      have e3 : (-(j1 : ℤ) + j2 + j0) = ((j0 : ℤ) - j1 + j2) := by ring
      rw [e1, e2, e3]; linarith
    have hd' : (n : ℤ) ∣ 2 * ((j1 : ℤ) + j2 - j0) := by convert h3 using 2; ring
    rcases hone j1 j2 j0 hsum' hd' with ha | hb
    · exact Or.inl (Or.inr (Or.inl ha))
    · exact Or.inr (Or.inr (Or.inl hb))

/-- Case (ii): the `3+3` equilateral split under `offTriple` kills all 6 flipped sign patterns and yields `isFam2`. -/
lemma case_ii_implies_2 {n j0 j1 j2 : ℕ} (hn : 0 < n)
    (hj0 : j0 < n) (hj1 : j1 < n) (hj2 : j2 < n)
    (ht : offTriple n j0 j1 j2)
    (h33 : ∃ (s0 s1 s2 : Bool),
      let angB : Bool → ℤ → ℤ := fun s t => if s then (n : ℤ) - 2 * t else 2 * t
      let a : ℤ := (j0 : ℤ) + j1 - j2
      let b : ℤ := (j0 : ℤ) - j1 + j2
      let c : ℤ := -(j0 : ℤ) + j1 + j2
      ((3 * (angB s1 b - angB s0 a)) % (6 * (n : ℤ)) = 2 * n ∧
       (3 * (angB s2 c - angB s0 a)) % (6 * (n : ℤ)) = 4 * n) ∨
      ((3 * (angB s1 b - angB s0 a)) % (6 * (n : ℤ)) = 4 * n ∧
       (3 * (angB s2 c - angB s0 a)) % (6 * (n : ℤ)) = 2 * n)) :
    isFam2 n j0 j1 j2 := by
  have hne := offsideCross_ne_1_5_7_11 hn hj0 hj1 hj2 ht
  rcases h33 with ⟨s0, s1, s2, h⟩
  dsimp only at h
  have hkill : ∀ j : ℕ, j < n → (12 * j ≠ n ∧ 12 * j ≠ 5 * n ∧ 12 * j ≠ 7 * n ∧ 12 * j ≠ 11 * n) →
      (3 * ((n : ℤ) - 4 * (j : ℤ))) % (6 * (n : ℤ)) ≠ 2 * (n : ℤ) ∧
      (3 * ((n : ℤ) - 4 * (j : ℤ))) % (6 * (n : ℤ)) ≠ 4 * (n : ℤ) ∧
      (3 * (4 * (j : ℤ) - (n : ℤ))) % (6 * (n : ℤ)) ≠ 2 * (n : ℤ) ∧
      (3 * (4 * (j : ℤ) - (n : ℤ))) % (6 * (n : ℤ)) ≠ 4 * (n : ℤ) := by
    intro j hj hnej
    have hmod_neg : ∀ x : ℤ, (-x) % (6 * (n : ℤ)) = 2 * (n : ℤ) ↔ x % (6 * (n : ℤ)) = 4 * (n : ℤ) := by
      intro x
      constructor <;> intro hm
      · have hq : -x = 6 * (n : ℤ) * ((-x) / (6 * (n : ℤ))) + 2 * (n : ℤ) := by
          have := Int.emod_add_mul_ediv (-x) (6 * (n : ℤ)); linarith
        have hx : x = 4 * (n : ℤ) + (-( (-x) / (6 * (n : ℤ)) ) - 1) * (6 * (n : ℤ)) := by linarith
        rw [hx, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      · have hq : x = 6 * (n : ℤ) * (x / (6 * (n : ℤ))) + 4 * (n : ℤ) := by
          have := Int.emod_add_mul_ediv x (6 * (n : ℤ)); linarith
        have hx : -x = 2 * (n : ℤ) + (-(x / (6 * (n : ℤ))) - 1) * (6 * (n : ℤ)) := by linarith
        rw [hx, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have hcase : ∀ r : ℤ, (r = 2 * (n : ℤ) ∨ r = 4 * (n : ℤ)) →
        (12 * (j : ℤ) - 3 * (n : ℤ)) % (6 * (n : ℤ)) ≠ r := by
      intro r hr hm
      have hq : 12 * (j : ℤ) - 3 * (n : ℤ) = 6 * (n : ℤ) * ((12 * (j : ℤ) - 3 * (n : ℤ)) / (6 * (n : ℤ))) + r := by
        have := Int.emod_add_mul_ediv (12 * (j : ℤ) - 3 * (n : ℤ)) (6 * (n : ℤ)); linarith
      set q := (12 * (j : ℤ) - 3 * (n : ℤ)) / (6 * (n : ℤ))
      have hq_rng : q = -1 ∨ q = 0 ∨ q = 1 := by
        have hlo : -3 * (n : ℤ) ≤ 12 * (j : ℤ) - 3 * (n : ℤ) := by omega
        have hhi : 12 * (j : ℤ) - 3 * (n : ℤ) < 9 * (n : ℤ) := by omega
        have hr_bnd : 2 * (n : ℤ) ≤ r ∧ r ≤ 4 * (n : ℤ) := by rcases hr with rfl | rfl <;> omega
        have : -1 ≤ q ∧ q ≤ 1 := by constructor <;> nlinarith
        omega
      rcases hr with rfl | rfl <;> rcases hq_rng with hq' | hq' | hq' <;> rw [hq'] at hq <;> omega
    have e1 : 3 * (4 * (j : ℤ) - (n : ℤ)) = 12 * (j : ℤ) - 3 * (n : ℤ) := by ring
    have e2 : 3 * ((n : ℤ) - 4 * (j : ℤ)) = -(12 * (j : ℤ) - 3 * (n : ℤ)) := by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hm; rw [e2, hmod_neg] at hm; exact hcase _ (Or.inr rfl) hm
    · intro hm; apply hcase (2 * (n : ℤ)) (Or.inl rfl)
      rw [e2] at hm
      have := (hmod_neg (-(12 * (j : ℤ) - 3 * (n : ℤ)))).mpr hm
      simpa using this
    · rw [e1]; exact hcase _ (Or.inl rfl)
    · rw [e1]; exact hcase _ (Or.inr rfl)
  have hdiv2 : ∀ x : ℤ, ((2 * x) % (6 * (n : ℤ)) = 2 * (n : ℤ) ↔ x % (3 * (n : ℤ)) = (n : ℤ)) ∧
      ((2 * x) % (6 * (n : ℤ)) = 4 * (n : ℤ) ↔ x % (3 * (n : ℤ)) = 2 * (n : ℤ)) := by
    intro x
    have hm : (2 * x) % (6 * (n : ℤ)) = 2 * (x % (3 * (n : ℤ))) := by
      rw [show 6 * (n : ℤ) = 2 * (3 * (n : ℤ)) by ring, Int.mul_emod_mul_of_pos _ _ (by norm_num : (0 : ℤ) < 2)]
    rw [hm]; constructor <;> omega
  have hneg3 : ∀ x : ℤ, ((-x) % (3 * (n : ℤ)) = (n : ℤ) ↔ x % (3 * (n : ℤ)) = 2 * (n : ℤ)) ∧
      ((-x) % (3 * (n : ℤ)) = 2 * (n : ℤ) ↔ x % (3 * (n : ℤ)) = (n : ℤ)) := by
    intro x
    have h1 : ∀ y : ℤ, (-y) % (3 * (n : ℤ)) = (n : ℤ) → y % (3 * (n : ℤ)) = 2 * (n : ℤ) := by
      intro y hm
      have hq : -y = 3 * (n : ℤ) * ((-y) / (3 * (n : ℤ))) + (n : ℤ) := by
        have := Int.emod_add_mul_ediv (-y) (3 * (n : ℤ)); linarith
      have hy : y = 2 * (n : ℤ) + (-((-y) / (3 * (n : ℤ))) - 1) * (3 * (n : ℤ)) := by linarith
      rw [hy, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have h2 : ∀ y : ℤ, (-y) % (3 * (n : ℤ)) = 2 * (n : ℤ) → y % (3 * (n : ℤ)) = (n : ℤ) := by
      intro y hm
      have hq : -y = 3 * (n : ℤ) * ((-y) / (3 * (n : ℤ))) + 2 * (n : ℤ) := by
        have := Int.emod_add_mul_ediv (-y) (3 * (n : ℤ)); linarith
      have hy : y = (n : ℤ) + (-((-y) / (3 * (n : ℤ))) - 1) * (3 * (n : ℤ)) := by linarith
      rw [hy, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    exact ⟨⟨h1 x, fun h => by simpa using h2 (-x) (by simpa using h)⟩,
           ⟨h2 x, fun h => by simpa using h1 (-x) (by simpa using h)⟩⟩
  cases s0 <;> cases s1 <;> cases s2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · -- (false, false, false)
    have e1 : 3 * (2 * ((j0 : ℤ) - j1 + j2) - 2 * ((j0 : ℤ) + j1 - j2)) = 2 * (6 * ((j2 : ℤ) - j1)) := by ring
    have e2 : 3 * (2 * (-(j0 : ℤ) + j1 + j2) - 2 * ((j0 : ℤ) + j1 - j2)) = 2 * (6 * ((j2 : ℤ) - j0)) := by ring
    rw [e1, e2] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(hdiv2 _).1.mp h1, (hdiv2 _).2.mp h2⟩
    · exact Or.inr ⟨(hdiv2 _).2.mp h1, (hdiv2 _).1.mp h2⟩
  · -- (false, false, true): kills j1
    have e2 : 3 * ((n : ℤ) - 2 * (-(j0 : ℤ) + j1 + j2) - 2 * ((j0 : ℤ) + j1 - j2)) = 3 * ((n : ℤ) - 4 * (j1 : ℤ)) := by ring
    rw [e2] at h
    have hk := hkill j1 hj1 hne.2.1
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact absurd h2 hk.2.1
    · exact absurd h2 hk.1
  · -- (false, true, false): kills j0
    have e1 : 3 * ((n : ℤ) - 2 * ((j0 : ℤ) - j1 + j2) - 2 * ((j0 : ℤ) + j1 - j2)) = 3 * ((n : ℤ) - 4 * (j0 : ℤ)) := by ring
    rw [e1] at h
    have hk := hkill j0 hj0 hne.1
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 hk.1
    · exact absurd h1 hk.2.1
  · -- (false, true, true): kills j0
    have e1 : 3 * ((n : ℤ) - 2 * ((j0 : ℤ) - j1 + j2) - 2 * ((j0 : ℤ) + j1 - j2)) = 3 * ((n : ℤ) - 4 * (j0 : ℤ)) := by ring
    rw [e1] at h
    have hk := hkill j0 hj0 hne.1
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 hk.1
    · exact absurd h1 hk.2.1
  · -- (true, false, false): kills j0
    have e1 : 3 * (2 * ((j0 : ℤ) - j1 + j2) - ((n : ℤ) - 2 * ((j0 : ℤ) + j1 - j2))) = 3 * (4 * (j0 : ℤ) - (n : ℤ)) := by ring
    rw [e1] at h
    have hk := hkill j0 hj0 hne.1
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 hk.2.2.1
    · exact absurd h1 hk.2.2.2
  · -- (true, false, true): kills j0
    have e1 : 3 * (2 * ((j0 : ℤ) - j1 + j2) - ((n : ℤ) - 2 * ((j0 : ℤ) + j1 - j2))) = 3 * (4 * (j0 : ℤ) - (n : ℤ)) := by ring
    rw [e1] at h
    have hk := hkill j0 hj0 hne.1
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 hk.2.2.1
    · exact absurd h1 hk.2.2.2
  · -- (true, true, false): kills j1
    have e2 : 3 * (2 * (-(j0 : ℤ) + j1 + j2) - ((n : ℤ) - 2 * ((j0 : ℤ) + j1 - j2))) = 3 * (4 * (j1 : ℤ) - (n : ℤ)) := by ring
    rw [e2] at h
    have hk := hkill j1 hj1 hne.2.1
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact absurd h2 hk.2.2.2
    · exact absurd h2 hk.2.2.1
  · -- (true, true, true)
    have e1 : 3 * ((n : ℤ) - 2 * ((j0 : ℤ) - j1 + j2) - ((n : ℤ) - 2 * ((j0 : ℤ) + j1 - j2))) =
        2 * (-(6 * ((j2 : ℤ) - j1))) := by ring
    have e2 : 3 * ((n : ℤ) - 2 * (-(j0 : ℤ) + j1 + j2) - ((n : ℤ) - 2 * ((j0 : ℤ) + j1 - j2))) =
        2 * (-(6 * ((j2 : ℤ) - j0))) := by ring
    rw [e1, e2] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨(hneg3 _).1.mp ((hdiv2 _).1.mp h1), (hneg3 _).2.mp ((hdiv2 _).2.mp h2)⟩
    · exact Or.inl ⟨(hneg3 _).2.mp ((hdiv2 _).2.mp h1), (hneg3 _).1.mp ((hdiv2 _).1.mp h2)⟩

/-- Helper for Case (iii) Subcase 3a: equilateral triple `p + q = 10, r = 10 + p` gives the `3+3` condition mod 60. -/
lemma equil30_mod60 {A B C : ℤ} {p : ℕ} (hp1 : 1 ≤ p) (hp5 : p ≤ 5)
    (hsgn : (sgnSin60 A * (absSin60 A : ℤ) = (p : ℤ) ∧ sgnSin60 B * (absSin60 B : ℤ) = (10 - p : ℕ) ∧
             sgnSin60 C * (absSin60 C : ℤ) = -((10 + p : ℕ) : ℤ)) ∨
            (sgnSin60 A * (absSin60 A : ℤ) = -(p : ℤ) ∧ sgnSin60 B * (absSin60 B : ℤ) = -((10 - p : ℕ) : ℤ) ∧
             sgnSin60 C * (absSin60 C : ℤ) = ((10 + p : ℕ) : ℤ))) :
    ∃ s0 s1 s2 : Bool,
      let ang60 : Bool → ℤ → ℤ := fun s x => if s then 30 - x else x
      ((3 * (ang60 s1 B - ang60 s0 A)) % 180 = 60 ∧ (3 * (ang60 s2 C - ang60 s0 A)) % 180 = 120) ∨
      ((3 * (ang60 s1 B - ang60 s0 A)) % 180 = 120 ∧ (3 * (ang60 s2 C - ang60 s0 A)) % 180 = 60) := by
  have hpick : ∀ (x : ℤ) (m : ℕ), 1 ≤ m → m ≤ 15 →
      (sgnSin60 x * (absSin60 x : ℤ) = (m : ℤ) →
        (∃ s : Bool, ((if s then 30 - x else x) - (m : ℤ)) % 60 = 0) ∧
        (∃ s : Bool, ((if s then 30 - x else x) - (30 - (m : ℤ))) % 60 = 0)) ∧
      (sgnSin60 x * (absSin60 x : ℤ) = -(m : ℤ) →
        (∃ s : Bool, ((if s then 30 - x else x) - (30 + (m : ℤ))) % 60 = 0) ∧
        (∃ s : Bool, ((if s then 30 - x else x) + (m : ℤ)) % 60 = 0)) := by
    intro x m hm1 hm15
    set r := (x % 60).toNat
    have hr0 : 0 ≤ x % 60 := Int.emod_nonneg x (by omega)
    have hr60 : x % 60 < 60 := Int.emod_lt_of_pos x (by omega)
    have hr_eq : (r : ℤ) = x % 60 := Int.toNat_of_nonneg hr0
    have hmod_x : ∀ c : ℤ, (x - c) % 60 = ((r : ℤ) - c) % 60 := fun c => by omega
    have hmod_30 : ∀ c : ℤ, (30 - x - c) % 60 = (30 - (r : ℤ) - c) % 60 := fun c => by omega
    have hmod_add : ∀ c : ℤ, (x + c) % 60 = ((r : ℤ) + c) % 60 := fun c => by omega
    have hmod_30a : ∀ c : ℤ, (30 - x + c) % 60 = (30 - (r : ℤ) + c) % 60 := fun c => by omega
    have hsg_cases : sgnSin60 x = 1 ∨ sgnSin60 x = -1 := by unfold sgnSin60; split_ifs <;> simp
    constructor
    · intro hpos
      have hsg : sgnSin60 x = 1 ∧ absSin60 x = m := by
        rcases hsg_cases with h | h
        · rw [h] at hpos; exact ⟨h, by omega⟩
        · rw [h] at hpos; omega
      have hrlt : r < 30 := by
        have h1 := hsg.1; unfold sgnSin60 at h1; rw [show (x % 60).toNat = r from rfl] at h1
        by_cases hlt : r < 30
        · exact hlt
        · simp [hlt] at h1
      have hrcase : r = m ∨ r = 30 - m := by
        have ha := hsg.2; simp only [absSin60, show (x % 60).toNat = r from rfl, hrlt, ↓reduceIte] at ha
        split_ifs at ha <;> omega
      constructor
      · rcases hrcase with hrm | hrm
        · exact ⟨false, by dsimp; rw [hmod_x]; omega⟩
        · exact ⟨true, by dsimp; rw [hmod_30]; omega⟩
      · rcases hrcase with hrm | hrm
        · exact ⟨true, by dsimp; rw [hmod_30]; omega⟩
        · exact ⟨false, by dsimp; rw [hmod_x]; omega⟩
    · intro hneg
      have hsg : sgnSin60 x = -1 ∧ absSin60 x = m := by
        rcases hsg_cases with h | h
        · rw [h] at hneg; omega
        · rw [h] at hneg; exact ⟨h, by omega⟩
      have hrge : 30 ≤ r := by
        have h1 := hsg.1; unfold sgnSin60 at h1; rw [show (x % 60).toNat = r from rfl] at h1
        by_cases hlt : r < 30
        · simp [hlt] at h1
        · omega
      have hrcase : r = 30 + m ∨ r = 60 - m := by
        have ha := hsg.2
        have hnlt : ¬(r < 30) := by omega
        simp only [absSin60, show (x % 60).toNat = r from rfl, hnlt, ↓reduceIte] at ha
        split_ifs at ha <;> omega
      constructor
      · rcases hrcase with hrm | hrm
        · exact ⟨false, by dsimp; rw [hmod_x]; omega⟩
        · exact ⟨true, by dsimp; rw [hmod_30]; omega⟩
      · rcases hrcase with hrm | hrm
        · exact ⟨true, by dsimp; rw [hmod_30a]; omega⟩
        · exact ⟨false, by dsimp; rw [hmod_add]; omega⟩
  rcases hsgn with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
  · obtain ⟨s0, hs0⟩ := (hpick A p hp1 (by omega)).1 hA |>.1
    obtain ⟨s1, hs1⟩ := (hpick B (10 - p) (by omega) (by omega)).1 hB |>.2
    obtain ⟨s2, hs2⟩ := (hpick C (10 + p) (by omega) (by omega)).2 hC |>.1
    refine ⟨s0, s1, s2, Or.inl ⟨?_, ?_⟩⟩
    · dsimp only; omega
    · dsimp only; omega
  · obtain ⟨s0, hs0⟩ := (hpick A p hp1 (by omega)).2 hA |>.2
    obtain ⟨s1, hs1⟩ := (hpick B (10 - p) (by omega) (by omega)).2 hB |>.1
    obtain ⟨s2, hs2⟩ := (hpick C (10 + p) (by omega) (by omega)).1 hC |>.2
    refine ⟨s0, s1, s2, Or.inr ⟨?_, ?_⟩⟩
    · dsimp only; omega
    · dsimp only; omega

/-- Case (iii): 60-grid triple implies `isFam1a ∨ isFam1b ∨ isFam2 ∨ isSpor`. -/
lemma case_iii_implies_fams {n j0 j1 j2 : ℕ} (hn : 0 < n)
    (hj0 : j0 < n) (hj1 : j1 < n) (hj2 : j2 < n)
    (ht : offTriple n j0 j1 j2)
    (hsum : Real.sin (2 * Real.pi * (((j0 : ℤ) + j1 - j2 : ℤ) : ℝ) / (n : ℝ)) +
            Real.sin (2 * Real.pi * (((j0 : ℤ) - j1 + j2 : ℤ) : ℝ) / (n : ℝ)) +
            Real.sin (2 * Real.pi * ((-(j0 : ℤ) + j1 + j2 : ℤ) : ℝ) / (n : ℝ)) = 0)
    (hd60 : (n : ℤ) ∣ 60 * ((j0 : ℤ) + j1 - j2) ∧
            (n : ℤ) ∣ 60 * ((j0 : ℤ) - j1 + j2) ∧
            (n : ℤ) ∣ 60 * (-(j0 : ℤ) + j1 + j2))
    (hsin30_eq : ∀ k : ℤ, Real.sin (Real.pi * (k : ℝ) / 30) = (sgnSin60 k : ℝ) * Real.sin (Real.pi * (absSin60 k : ℝ) / 30))
    (hsin30_cls : ∀ {p q r : ℕ}, 1 ≤ p → p ≤ q → q < r → r ≤ 15 →
      Real.sin (Real.pi * (p : ℝ) / 30) + Real.sin (Real.pi * (q : ℝ) / 30) = Real.sin (Real.pi * (r : ℝ) / 30) →
      (p + q = 10 ∧ r = 10 + p) ∨ (p = 3 ∧ q = 5 ∧ r = 9))
    (hoff_scale : ∀ {n m x y : ℕ}, 0 < m → (offsideCross (n * m) (x * m) (y * m) ↔ offsideCross n x y))
    (hspor48_mem : ∀ {k0 k1 k2 : ℕ}, k0 < 60 → k1 < 60 → k2 < 60 →
      offsideCross 60 k0 k1 → offsideCross 60 k1 k2 → offsideCross 60 k2 k0 →
      isSpor359 ((k0 : ℤ) + k1 - k2) ((k0 : ℤ) - k1 + k2) (-(k0 : ℤ) + k1 + k2) = true →
      (k0, k1, k2) ∈ spor48List) :
    isFam1a n j0 j1 j2 ∨ isFam1b n j0 j1 j2 ∨ isFam2 n j0 j1 j2 ∨ isSpor n j0 j1 j2 := by
  set a : ℤ := (j0 : ℤ) + j1 - j2
  set b : ℤ := (j0 : ℤ) - j1 + j2
  set c : ℤ := -(j0 : ℤ) + j1 + j2
  rcases hd60 with ⟨⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩⟩
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hAR : 2 * Real.pi * (a : ℝ) / (n : ℝ) = Real.pi * (A : ℝ) / 30 := by
    have h1 : 60 * (a : ℝ) = (n : ℝ) * (A : ℝ) := by exact_mod_cast hA
    field_simp [hnR]; linarith
  have hBR : 2 * Real.pi * (b : ℝ) / (n : ℝ) = Real.pi * (B : ℝ) / 30 := by
    have h1 : 60 * (b : ℝ) = (n : ℝ) * (B : ℝ) := by exact_mod_cast hB
    field_simp [hnR]; linarith
  have hCR : 2 * Real.pi * (c : ℝ) / (n : ℝ) = Real.pi * (C : ℝ) / 30 := by
    have h1 : 60 * (c : ℝ) = (n : ℝ) * (C : ℝ) := by exact_mod_cast hC
    field_simp [hnR]; linarith
  have hsum30 : Real.sin (Real.pi * (A : ℝ) / 30) + Real.sin (Real.pi * (B : ℝ) / 30) +
      Real.sin (Real.pi * (C : ℝ) / 30) = 0 := by
    rw [← hAR, ← hBR, ← hCR]; exact hsum
  have habs0_dvd : ∀ (x X : ℤ), 60 * x = (n : ℤ) * X → absSin60 X = 0 → (n : ℤ) ∣ 2 * x := by
    intro x X hX habs
    have h30 : 30 ∣ X := by
      simp only [absSin60] at habs
      have h0 := Int.emod_nonneg X (by omega : (60 : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos X (by omega : (0 : ℤ) < 60)
      have hmod : X % 60 = 0 ∨ X % 60 = 30 := by split_ifs at habs <;> omega
      exact ⟨X / 30, by omega⟩
    rcases h30 with ⟨k, rfl⟩
    exact ⟨k, by linarith⟩
  by_cases ha0 : absSin60 A = 0
  · rcases case_i_implies_1a_or_1b hn hsum (Or.inl (habs0_dvd a A hA ha0)) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  by_cases hb0 : absSin60 B = 0
  · rcases case_i_implies_1a_or_1b hn hsum (Or.inr (Or.inl (habs0_dvd b B hB hb0))) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  by_cases hc0 : absSin60 C = 0
  · rcases case_i_implies_1a_or_1b hn hsum (Or.inr (Or.inr (habs0_dvd c C hC hc0))) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  -- Helper: from equilateral mod 60 on ANY permutation of (A, B, C), deduce `isFam2`!
  have hlift_equil : (∃ s0 s1 s2 : Bool,
      let ang60 : Bool → ℤ → ℤ := fun s x => if s then 30 - x else x
      ((3 * (ang60 s1 B - ang60 s0 A)) % 180 = 60 ∧ (3 * (ang60 s2 C - ang60 s0 A)) % 180 = 120) ∨
      ((3 * (ang60 s1 B - ang60 s0 A)) % 180 = 120 ∧ (3 * (ang60 s2 C - ang60 s0 A)) % 180 = 60)) →
      isFam2 n j0 j1 j2 := by
    rintro ⟨s0, s1, s2, h60⟩
    apply case_ii_implies_2 hn hj0 hj1 hj2 ht
    refine ⟨s0, s1, s2, ?_⟩
    have hscale : ∀ (sX sY : Bool) (x X y Y : ℤ), 60 * x = (n : ℤ) * X → 60 * y = (n : ℤ) * Y →
        let angB : Bool → ℤ → ℤ := fun s t => if s then (n : ℤ) - 2 * t else 2 * t
        let ang60 : Bool → ℤ → ℤ := fun s t => if s then 30 - t else t
        ((3 * (ang60 sY Y - ang60 sX X)) % 180 = 60 → (3 * (angB sY y - angB sX x)) % (6 * (n : ℤ)) = 2 * (n : ℤ)) ∧
        ((3 * (ang60 sY Y - ang60 sX X)) % 180 = 120 → (3 * (angB sY y - angB sX x)) % (6 * (n : ℤ)) = 4 * (n : ℤ)) := by
      intro sX sY x X y Y hX hY
      have hrel : 30 * ((if sY then (n : ℤ) - 2 * y else 2 * y) - (if sX then (n : ℤ) - 2 * x else 2 * x)) =
          (n : ℤ) * ((if sY then 30 - Y else Y) - (if sX then 30 - X else X)) := by
        cases sX <;> cases sY <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
      constructor <;> intro hm
      · dsimp only at hm
        set q := (3 * ((if sY then 30 - Y else Y) - (if sX then 30 - X else X))) / 180
        have hq : 3 * ((if sY then 30 - Y else Y) - (if sX then 30 - X else X)) = 180 * q + 60 := by
          have := Int.emod_add_mul_ediv (3 * ((if sY then 30 - Y else Y) - (if sX then 30 - X else X))) 180
          linarith
        have h3 : 3 * ((if sY then (n : ℤ) - 2 * y else 2 * y) - (if sX then (n : ℤ) - 2 * x else 2 * x)) =
            2 * (n : ℤ) + q * (6 * (n : ℤ)) := by
          have h30 : 30 * (3 * ((if sY then (n : ℤ) - 2 * y else 2 * y) - (if sX then (n : ℤ) - 2 * x else 2 * x))) =
              30 * (2 * (n : ℤ) + q * (6 * (n : ℤ))) := by linear_combination 3 * hrel + (n : ℤ) * hq
          linarith
        dsimp only; rw [h3, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      · dsimp only at hm
        set q := (3 * ((if sY then 30 - Y else Y) - (if sX then 30 - X else X))) / 180
        have hq : 3 * ((if sY then 30 - Y else Y) - (if sX then 30 - X else X)) = 180 * q + 120 := by
          have := Int.emod_add_mul_ediv (3 * ((if sY then 30 - Y else Y) - (if sX then 30 - X else X))) 180
          linarith
        have h3 : 3 * ((if sY then (n : ℤ) - 2 * y else 2 * y) - (if sX then (n : ℤ) - 2 * x else 2 * x)) =
            4 * (n : ℤ) + q * (6 * (n : ℤ)) := by
          have h30 : 30 * (3 * ((if sY then (n : ℤ) - 2 * y else 2 * y) - (if sX then (n : ℤ) - 2 * x else 2 * x))) =
              30 * (4 * (n : ℤ) + q * (6 * (n : ℤ))) := by linear_combination 3 * hrel + (n : ℤ) * hq
          linarith
        dsimp only; rw [h3, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    dsimp only at h60 ⊢
    rcases h60 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(hscale s0 s1 a A b B hA hB).1 h1, (hscale s0 s2 a A c C hA hC).2 h2⟩
    · exact Or.inr ⟨(hscale s0 s1 a A b B hA hB).2 h1, (hscale s0 s2 a A c C hA hC).1 h2⟩
  -- Helper: from `isSpor359 A B C = true`, deduce `isSpor n j0 j1 j2`!
  have hlift_spor : isSpor359 A B C = true → isSpor n j0 j1 j2 := by
    intro hsp
    have hodd : ∀ X : ℤ, (sgnSin60 X * (absSin60 X : ℤ) = 3 ∨ sgnSin60 X * (absSin60 X : ℤ) = -3 ∨
        sgnSin60 X * (absSin60 X : ℤ) = 5 ∨ sgnSin60 X * (absSin60 X : ℤ) = -5 ∨
        sgnSin60 X * (absSin60 X : ℤ) = 9 ∨ sgnSin60 X * (absSin60 X : ℤ) = -9) → X % 2 = 1 := by
      intro X hX
      have hsg : sgnSin60 X = 1 ∨ sgnSin60 X = -1 := by unfold sgnSin60; split_ifs <;> simp
      have ha : absSin60 X = 3 ∨ absSin60 X = 5 ∨ absSin60 X = 9 := by
        rcases hsg with hs | hs <;> rw [hs] at hX <;> omega
      have h0 := Int.emod_nonneg X (by omega : (60 : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos X (by omega : (0 : ℤ) < 60)
      rcases ha with ha | ha | ha <;> (simp only [absSin60] at ha; split_ifs at ha <;> omega)
    have hABC_odd : A % 2 = 1 ∧ B % 2 = 1 ∧ C % 2 = 1 := by
      have hsp' := hsp; unfold isSpor359 at hsp'
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp'
      refine ⟨hodd A ?_, hodd B ?_, hodd C ?_⟩ <;>
        (rcases hsp' with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> simp [h])
    have he0 : (n : ℤ) * ((A + B) / 2) = 60 * (j0 : ℤ) := by
      have h2 : 2 * ((A + B) / 2) = A + B := by omega
      have hsumAB : (n : ℤ) * (A + B) = 60 * (2 * (j0 : ℤ)) := by
        have : a + b = 2 * (j0 : ℤ) := by dsimp [a, b]; ring
        linear_combination -hA - hB + 60 * this
      have h2e : 2 * ((n : ℤ) * ((A + B) / 2)) = 2 * (60 * (j0 : ℤ)) := by
        linear_combination (n : ℤ) * h2 + hsumAB
      linarith
    have he1 : (n : ℤ) * ((A + C) / 2) = 60 * (j1 : ℤ) := by
      have h2 : 2 * ((A + C) / 2) = A + C := by omega
      have hsumAC : (n : ℤ) * (A + C) = 60 * (2 * (j1 : ℤ)) := by
        have : a + c = 2 * (j1 : ℤ) := by dsimp [a, c]; ring
        linear_combination -hA - hC + 60 * this
      have h2e : 2 * ((n : ℤ) * ((A + C) / 2)) = 2 * (60 * (j1 : ℤ)) := by
        linear_combination (n : ℤ) * h2 + hsumAC
      linarith
    have he2 : (n : ℤ) * ((B + C) / 2) = 60 * (j2 : ℤ) := by
      have h2 : 2 * ((B + C) / 2) = B + C := by omega
      have hsumBC : (n : ℤ) * (B + C) = 60 * (2 * (j2 : ℤ)) := by
        have : b + c = 2 * (j2 : ℤ) := by dsimp [b, c]; ring
        linear_combination -hB - hC + 60 * this
      have h2e : 2 * ((n : ℤ) * ((B + C) / 2)) = 2 * (60 * (j2 : ℤ)) := by
        linear_combination (n : ℤ) * h2 + hsumBC
      linarith
    set k0 := ((A + B) / 2).toNat
    set k1 := ((A + C) / 2).toNat
    set k2 := ((B + C) / 2).toNat
    have hnZpos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
    have hk0_nn : 0 ≤ (A + B) / 2 := nonneg_of_mul_nonneg_right (by rw [he0]; omega) hnZpos
    have hk1_nn : 0 ≤ (A + C) / 2 := nonneg_of_mul_nonneg_right (by rw [he1]; omega) hnZpos
    have hk2_nn : 0 ≤ (B + C) / 2 := nonneg_of_mul_nonneg_right (by rw [he2]; omega) hnZpos
    have hk0_eq : (k0 : ℤ) = (A + B) / 2 := Int.toNat_of_nonneg hk0_nn
    have hk1_eq : (k1 : ℤ) = (A + C) / 2 := Int.toNat_of_nonneg hk1_nn
    have hk2_eq : (k2 : ℤ) = (B + C) / 2 := Int.toNat_of_nonneg hk2_nn
    have hk0_mul : 60 * j0 = k0 * n := by
      have : (60 * (j0 : ℤ)) = (k0 : ℤ) * (n : ℤ) := by rw [hk0_eq, mul_comm _ (n : ℤ)]; exact he0.symm
      exact_mod_cast this
    have hk1_mul : 60 * j1 = k1 * n := by
      have : (60 * (j1 : ℤ)) = (k1 : ℤ) * (n : ℤ) := by rw [hk1_eq, mul_comm _ (n : ℤ)]; exact he1.symm
      exact_mod_cast this
    have hk2_mul : 60 * j2 = k2 * n := by
      have : (60 * (j2 : ℤ)) = (k2 : ℤ) * (n : ℤ) := by rw [hk2_eq, mul_comm _ (n : ℤ)]; exact he2.symm
      exact_mod_cast this
    have hk0_lt : k0 < 60 := lt_of_mul_lt_mul_right (by rw [← hk0_mul]; omega : k0 * n < 60 * n) (Nat.zero_le n)
    have hk1_lt : k1 < 60 := lt_of_mul_lt_mul_right (by rw [← hk1_mul]; omega : k1 * n < 60 * n) (Nat.zero_le n)
    have hk2_lt : k2 < 60 := lt_of_mul_lt_mul_right (by rw [← hk2_mul]; omega : k2 * n < 60 * n) (Nat.zero_le n)
    have hoff_eq : ∀ {x y kx ky : ℕ}, 60 * x = kx * n → 60 * y = ky * n →
        offsideCross n x y → offsideCross 60 kx ky := by
      intro x y kx ky hx hy hxy
      have h1 : offsideCross (n * 60) (x * 60) (y * 60) := (hoff_scale (by omega : 0 < 60)).mpr hxy
      rw [show n * 60 = 60 * n by ring, show x * 60 = kx * n by linarith, show y * 60 = ky * n by linarith] at h1
      exact (hoff_scale hn).mp h1
    have hA' : (k0 : ℤ) + k1 - k2 = A := by omega
    have hB' : (k0 : ℤ) - k1 + k2 = B := by omega
    have hC' : -(k0 : ℤ) + k1 + k2 = C := by omega
    have hmem : (k0, k1, k2) ∈ spor48List := hspor48_mem hk0_lt hk1_lt hk2_lt
      (hoff_eq hk0_mul hk1_mul ht.1) (hoff_eq hk1_mul hk2_mul ht.2.1) (hoff_eq hk2_mul hk0_mul ht.2.2)
      (by rwa [hA', hB', hC'])
    exact ⟨(k0, k1, k2), hmem, hk0_mul, hk1_mul, hk2_mul⟩
  -- Now reduce `(A, B, C)` to ordered `1 ≤ p ≤ q < r ≤ 15` and apply `hsin30_cls`!
  have habs_le : ∀ X : ℤ, absSin60 X ≤ 15 := by
    intro X; simp only [absSin60]
    have h0 := Int.emod_nonneg X (by omega : (60 : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos X (by omega : (0 : ℤ) < 60)
    split_ifs <;> omega
  have hsin_pos : ∀ m : ℕ, 1 ≤ m → m ≤ 15 → 0 < Real.sin (Real.pi * (m : ℝ) / 30) := by
    intro m hm1 hm15
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega); positivity
    · have : (m : ℝ) ≤ 15 := by exact_mod_cast hm15
      nlinarith [Real.pi_pos]
  have hsin_lt : ∀ m1 m2 : ℕ, m1 ≤ 15 → m2 ≤ 15 →
      Real.sin (Real.pi * (m1 : ℝ) / 30) < Real.sin (Real.pi * (m2 : ℝ) / 30) → m1 < m2 := by
    intro m1 m2 h1 h2 hlt
    by_contra hge
    have hle : m2 ≤ m1 := by omega
    have hmono := Real.strictMonoOn_sin.monotoneOn
    have hm2_mem : Real.pi * (m2 : ℝ) / 30 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have : (m2 : ℝ) ≤ 15 := by exact_mod_cast h2
      constructor <;> nlinarith [Real.pi_pos]
    have hm1_mem : Real.pi * (m1 : ℝ) / 30 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have : (m1 : ℝ) ≤ 15 := by exact_mod_cast h1
      constructor <;> nlinarith [Real.pi_pos]
    have harg : Real.pi * (m2 : ℝ) / 30 ≤ Real.pi * (m1 : ℝ) / 30 := by
      have : (m2 : ℝ) ≤ (m1 : ℝ) := by exact_mod_cast hle
      nlinarith [Real.pi_pos]
    linarith [hmono hm2_mem hm1_mem harg]
  have hsolve_pair : ∀ (X Y Z : ℤ),
      1 ≤ absSin60 X → 1 ≤ absSin60 Y → 1 ≤ absSin60 Z →
      Real.sin (Real.pi * (absSin60 X : ℝ) / 30) + Real.sin (Real.pi * (absSin60 Y : ℝ) / 30) =
        Real.sin (Real.pi * (absSin60 Z : ℝ) / 30) →
      (∃ p : ℕ, 1 ≤ p ∧ p ≤ 5 ∧
        ((absSin60 X = p ∧ absSin60 Y = 10 - p ∧ absSin60 Z = 10 + p) ∨
         (absSin60 Y = p ∧ absSin60 X = 10 - p ∧ absSin60 Z = 10 + p))) ∨
      ((absSin60 X = 3 ∧ absSin60 Y = 5 ∧ absSin60 Z = 9) ∨
       (absSin60 X = 5 ∧ absSin60 Y = 3 ∧ absSin60 Z = 9)) := by
    intro X Y Z hX hY hZ hEq
    have hX15 := habs_le X; have hY15 := habs_le Y; have hZ15 := habs_le Z
    have hXZ : absSin60 X < absSin60 Z := hsin_lt _ _ hX15 hZ15 (by linarith [hsin_pos _ hY hY15])
    have hYZ : absSin60 Y < absSin60 Z := hsin_lt _ _ hY15 hZ15 (by linarith [hsin_pos _ hX hX15])
    rcases le_total (absSin60 X) (absSin60 Y) with hle | hle
    · rcases hsin30_cls hX hle hYZ hZ15 hEq with ⟨hpq, hr⟩ | ⟨h3, h5, h9⟩
      · exact Or.inl ⟨absSin60 X, hX, by omega, Or.inl ⟨rfl, by omega, hr⟩⟩
      · exact Or.inr (Or.inl ⟨h3, h5, h9⟩)
    · rcases hsin30_cls hY hle hXZ hZ15 (by linarith) with ⟨hpq, hr⟩ | ⟨h3, h5, h9⟩
      · exact Or.inl ⟨absSin60 Y, hY, by omega, Or.inr ⟨rfl, by omega, hr⟩⟩
      · exact Or.inr (Or.inr ⟨h5, h3, h9⟩)
  -- Helper: permute equil30_mod60 from any permutation of (A, B, C) back to (A, B, C)!
  have hequil_perm : ∀ {X Y Z : ℤ},
      (∃ s0 s1 s2 : Bool,
        let ang60 : Bool → ℤ → ℤ := fun s x => if s then 30 - x else x
        ((3 * (ang60 s1 Y - ang60 s0 X)) % 180 = 60 ∧ (3 * (ang60 s2 Z - ang60 s0 X)) % 180 = 120) ∨
        ((3 * (ang60 s1 Y - ang60 s0 X)) % 180 = 120 ∧ (3 * (ang60 s2 Z - ang60 s0 X)) % 180 = 60)) →
      (X = A ∧ Y = B ∧ Z = C ∨ X = A ∧ Y = C ∧ Z = B ∨
       X = B ∧ Y = A ∧ Z = C ∨ X = B ∧ Y = C ∧ Z = A ∨
       X = C ∧ Y = A ∧ Z = B ∨ X = C ∧ Y = B ∧ Z = A) →
      isFam2 n j0 j1 j2 := by
    intro X Y Z ⟨sX, sY, sZ, hXYZ⟩ hperm
    apply hlift_equil
    dsimp only at hXYZ
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨sX, sY, sZ, hXYZ⟩
    · refine ⟨sX, sZ, sY, ?_⟩; dsimp only; rcases hXYZ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩]
    · refine ⟨sY, sX, sZ, ?_⟩; dsimp only; rcases hXYZ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨by omega, by omega⟩; exact Or.inl ⟨by omega, by omega⟩]
    · refine ⟨sZ, sX, sY, ?_⟩; dsimp only; rcases hXYZ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl ⟨by omega, by omega⟩; exact Or.inr ⟨by omega, by omega⟩]
    · refine ⟨sY, sZ, sX, ?_⟩; dsimp only; rcases hXYZ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl ⟨by omega, by omega⟩; exact Or.inr ⟨by omega, by omega⟩]
    · refine ⟨sZ, sY, sX, ?_⟩; dsimp only; rcases hXYZ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨by omega, by omega⟩; exact Or.inl ⟨by omega, by omega⟩]
  -- Split by signs of A, B, C (each in {1, -1})!
  rw [hsin30_eq A, hsin30_eq B, hsin30_eq C] at hsum30
  have hsgA : sgnSin60 A = 1 ∨ sgnSin60 A = -1 := by unfold sgnSin60; split_ifs <;> simp
  have hsgB : sgnSin60 B = 1 ∨ sgnSin60 B = -1 := by unfold sgnSin60; split_ifs <;> simp
  have hsgC : sgnSin60 C = 1 ∨ sgnSin60 C = -1 := by unfold sgnSin60; split_ifs <;> simp
  have hA1 : 1 ≤ absSin60 A := by omega
  have hB1 : 1 ≤ absSin60 B := by omega
  have hC1 : 1 ≤ absSin60 C := by omega
  have hposA := hsin_pos _ hA1 (habs_le A)
  have hposB := hsin_pos _ hB1 (habs_le B)
  have hposC := hsin_pos _ hC1 (habs_le C)
  rcases hsgA with hsA | hsA <;> rcases hsgB with hsB | hsB <;> rcases hsgC with hsC | hsC
  · rw [hsA, hsB, hsC] at hsum30; norm_num at hsum30; linarith
  · rw [hsA, hsB, hsC] at hsum30; norm_num at hsum30
    rcases hsolve_pair A B C hA1 hB1 hC1 (by linarith) with ⟨p, hp1, hp5, h1 | h2⟩ | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inl (hequil_perm (equil30_mod60 hp1 hp5 (Or.inl ⟨by rw [hsA, h1.1]; ring, by rw [hsB, h1.2.1]; ring, by rw [hsC, h1.2.2]; ring⟩)) (Or.inl ⟨rfl, rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inl (hequil_perm (equil30_mod60 hp1 hp5 (Or.inl ⟨by rw [hsB, h2.1]; ring, by rw [hsA, h2.2.1]; ring, by rw [hsC, h2.2.2]; ring⟩)) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (hlift_spor (by dsimp only [isSpor359]; rw [hsA, hsB, hsC, h1, h2, h3]; rfl))))
    · exact Or.inr (Or.inr (Or.inr (hlift_spor (by dsimp only [isSpor359]; rw [hsA, hsB, hsC, h1, h2, h3]; rfl))))
  · rw [hsA, hsB, hsC] at hsum30; norm_num at hsum30
    rcases hsolve_pair A C B hA1 hC1 hB1 (by linarith) with ⟨p, hp1, hp5, h1 | h2⟩ | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inl (hequil_perm (equil30_mod60 hp1 hp5 (Or.inl ⟨by rw [hsA, h1.1]; ring, by rw [hsC, h1.2.1]; ring, by rw [hsB, h1.2.2]; ring⟩)) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inl (hequil_perm (equil30_mod60 hp1 hp5 (Or.inl ⟨by rw [hsC, h2.1]; ring, by rw [hsA, h2.2.1]; ring, by rw [hsB, h2.2.2]; ring⟩)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (hlift_spor (by dsimp only [isSpor359]; rw [hsA, hsB, hsC, h1, h2, h3]; rfl))))
    · exact Or.inr (Or.inr (Or.inr (hlift_spor (by dsimp only [isSpor359]; rw [hsA, hsB, hsC, h1, h2, h3]; rfl))))
  · rw [hsA, hsB, hsC] at hsum30; norm_num at hsum30
    rcases hsolve_pair B C A hB1 hC1 hA1 (by linarith) with ⟨p, hp1, hp5, h1 | h2⟩ | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inl (hequil_perm (equil30_mod60 hp1 hp5 (Or.inr ⟨by rw [hsB, h1.1]; ring, by rw [hsC, h1.2.1]; ring, by rw [hsA, h1.2.2]; ring⟩)) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inl (hequil_perm (equil30_mod60 hp1 hp5 (Or.inr ⟨by rw [hsC, h2.1]; ring, by rw [hsB, h2.2.1]; ring, by rw [hsA, h2.2.2]; ring⟩)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (hlift_spor (by dsimp only [isSpor359]; rw [hsA, hsB, hsC, h1, h2, h3]; rfl))))
    · exact Or.inr (Or.inr (Or.inr (hlift_spor (by dsimp only [isSpor359]; rw [hsA, hsB, hsC, h1, h2, h3]; rfl))))
  · rw [hsA, hsB, hsC] at hsum30; norm_num at hsum30
    rcases hsolve_pair B C A hB1 hC1 hA1 (by linarith) with ⟨p, hp1, hp5, h1 | h2⟩ | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inl (hequil_perm (equil30_mod60 hp1 hp5 (Or.inl ⟨by rw [hsB, h1.1]; ring, by rw [hsC, h1.2.1]; ring, by rw [hsA, h1.2.2]; ring⟩)) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inl (hequil_perm (equil30_mod60 hp1 hp5 (Or.inl ⟨by rw [hsC, h2.1]; ring, by rw [hsB, h2.2.1]; ring, by rw [hsA, h2.2.2]; ring⟩)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (hlift_spor (by dsimp only [isSpor359]; rw [hsA, hsB, hsC, h1, h2, h3]; rfl))))
    · exact Or.inr (Or.inr (Or.inr (hlift_spor (by dsimp only [isSpor359]; rw [hsA, hsB, hsC, h1, h2, h3]; rfl))))
  · rw [hsA, hsB, hsC] at hsum30; norm_num at hsum30
    rcases hsolve_pair A C B hA1 hC1 hB1 (by linarith) with ⟨p, hp1, hp5, h1 | h2⟩ | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inl (hequil_perm (equil30_mod60 hp1 hp5 (Or.inr ⟨by rw [hsA, h1.1]; ring, by rw [hsC, h1.2.1]; ring, by rw [hsB, h1.2.2]; ring⟩)) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inl (hequil_perm (equil30_mod60 hp1 hp5 (Or.inr ⟨by rw [hsC, h2.1]; ring, by rw [hsA, h2.2.1]; ring, by rw [hsB, h2.2.2]; ring⟩)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (hlift_spor (by dsimp only [isSpor359]; rw [hsA, hsB, hsC, h1, h2, h3]; rfl))))
    · exact Or.inr (Or.inr (Or.inr (hlift_spor (by dsimp only [isSpor359]; rw [hsA, hsB, hsC, h1, h2, h3]; rfl))))
  · rw [hsA, hsB, hsC] at hsum30; norm_num at hsum30
    rcases hsolve_pair A B C hA1 hB1 hC1 (by linarith) with ⟨p, hp1, hp5, h1 | h2⟩ | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inl (hequil_perm (equil30_mod60 hp1 hp5 (Or.inr ⟨by rw [hsA, h1.1]; ring, by rw [hsB, h1.2.1]; ring, by rw [hsC, h1.2.2]; ring⟩)) (Or.inl ⟨rfl, rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inl (hequil_perm (equil30_mod60 hp1 hp5 (Or.inr ⟨by rw [hsB, h2.1]; ring, by rw [hsA, h2.2.1]; ring, by rw [hsC, h2.2.2]; ring⟩)) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (hlift_spor (by dsimp only [isSpor359]; rw [hsA, hsB, hsC, h1, h2, h3]; rfl))))
    · exact Or.inr (Or.inr (Or.inr (hlift_spor (by dsimp only [isSpor359]; rw [hsA, hsB, hsC, h1, h2, h3]; rfl))))
  · rw [hsA, hsB, hsC] at hsum30; norm_num at hsum30; linarith

/-- Reverse soundness: any member of `Fam1a ∪ Fam1b ∪ Fam2 ∪ Spor` satisfies the triple sine-sum equation. -/
lemma fams_implies_sin_sum_zero {n j0 j1 j2 : ℕ} (hn : 0 < n)
    (hspor_sound : ∀ t ∈ spor48List,
      isSpor359 ((t.1 : ℤ) + t.2.1 - t.2.2) ((t.1 : ℤ) - t.2.1 + t.2.2) (-(t.1 : ℤ) + t.2.1 + t.2.2) = true)
    (hspor_sin0 : ∀ {A B C : ℤ}, isSpor359 A B C = true →
      Real.sin (Real.pi * (A : ℝ) / 30) + Real.sin (Real.pi * (B : ℝ) / 30) + Real.sin (Real.pi * (C : ℝ) / 30) = 0)
    (hfam : isFam1a n j0 j1 j2 ∨ isFam1b n j0 j1 j2 ∨ isFam2 n j0 j1 j2 ∨ isSpor n j0 j1 j2) :
    Real.sin (2 * Real.pi * (((j0 : ℤ) + j1 - j2 : ℤ) : ℝ) / (n : ℝ)) +
    Real.sin (2 * Real.pi * (((j0 : ℤ) - j1 + j2 : ℤ) : ℝ) / (n : ℝ)) +
    Real.sin (2 * Real.pi * ((-(j0 : ℤ) + j1 + j2 : ℤ) : ℝ) / (n : ℝ)) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1a0 : ∀ x y z : ℕ, isFam1a0 n x y z →
      Real.sin (2 * Real.pi * (((x : ℤ) + y - z : ℤ) : ℝ) / (n : ℝ)) +
      Real.sin (2 * Real.pi * (((x : ℤ) - y + z : ℤ) : ℝ) / (n : ℝ)) +
      Real.sin (2 * Real.pi * ((-(x : ℤ) + y + z : ℤ) : ℝ) / (n : ℝ)) = 0 := by
    rintro x y z ⟨h2z, h2xy⟩
    have dz : (n : ℤ) ∣ 2 * (z : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero h2z
    have dxy : (n : ℤ) ∣ 2 * ((x : ℤ) + y) := by exact_mod_cast Nat.dvd_of_mod_eq_zero h2xy
    have da : (n : ℤ) ∣ 2 * ((x : ℤ) + y - z) := by
      rcases dxy with ⟨k1, hk1⟩; rcases dz with ⟨k2, hk2⟩; exact ⟨k1 - k2, by linarith⟩
    have h0 := (sin_two_pi_div_eq_zero_iff hn _).mpr da
    have hbc : Real.sin (2 * Real.pi * (((x : ℤ) - y + z : ℤ) : ℝ) / (n : ℝ)) +
        Real.sin (2 * Real.pi * ((-(x : ℤ) + y + z : ℤ) : ℝ) / (n : ℝ)) = 0 :=
      (sin_add_sin_rat_eq_zero_iff hn _ _).mpr (Or.inl (by convert dz using 1; ring))
    linarith
  have h1b0 : ∀ x y z : ℕ, isFam1b0 n x y z →
      Real.sin (2 * Real.pi * (((x : ℤ) + y - z : ℤ) : ℝ) / (n : ℝ)) +
      Real.sin (2 * Real.pi * (((x : ℤ) - y + z : ℤ) : ℝ) / (n : ℝ)) +
      Real.sin (2 * Real.pi * ((-(x : ℤ) + y + z : ℤ) : ℝ) / (n : ℝ)) = 0 := by
    rintro x y z ⟨ha, hsub⟩
    have h0 := (sin_two_pi_div_eq_zero_iff hn _).mpr (Int.dvd_of_emod_eq_zero ha)
    have hbc : Real.sin (2 * Real.pi * (((x : ℤ) - y + z : ℤ) : ℝ) / (n : ℝ)) +
        Real.sin (2 * Real.pi * ((-(x : ℤ) + y + z : ℤ) : ℝ) / (n : ℝ)) = 0 :=
      (sin_add_sin_rat_eq_zero_iff hn _ _).mpr (Or.inr (by convert hsub using 2; ring))
    linarith
  have htri_sin : ∀ θ : ℝ, Real.sin θ + Real.sin (θ + 2 * Real.pi / 3) + Real.sin (θ + 4 * Real.pi / 3) = 0 := by
    intro θ
    have h := Real.sin_add_sin (θ + 2 * Real.pi / 3) (θ + 4 * Real.pi / 3)
    rw [show (θ + 2 * Real.pi / 3 + (θ + 4 * Real.pi / 3)) / 2 = θ + Real.pi by ring,
        show (θ + 2 * Real.pi / 3 - (θ + 4 * Real.pi / 3)) / 2 = -(Real.pi / 3) by ring,
        Real.sin_add_pi, Real.cos_neg, Real.cos_pi_div_three] at h
    linarith
  rcases hfam with (h | h | h) | (h | h | h) | h2 | ⟨t, ht, h0, h1, h2⟩
  · exact h1a0 j0 j1 j2 h
  · have := h1a0 j1 j2 j0 h
    have e1 : ((j1 : ℤ) + j2 - j0) = (-(j0 : ℤ) + j1 + j2) := by ring
    have e2 : ((j1 : ℤ) - j2 + j0) = ((j0 : ℤ) + j1 - j2) := by ring
    have e3 : (-(j1 : ℤ) + j2 + j0) = ((j0 : ℤ) - j1 + j2) := by ring
    rw [e1, e2, e3] at this; linarith
  · have := h1a0 j2 j0 j1 h
    have e1 : ((j2 : ℤ) + j0 - j1) = ((j0 : ℤ) - j1 + j2) := by ring
    have e2 : ((j2 : ℤ) - j0 + j1) = (-(j0 : ℤ) + j1 + j2) := by ring
    have e3 : (-(j2 : ℤ) + j0 + j1) = ((j0 : ℤ) + j1 - j2) := by ring
    rw [e1, e2, e3] at this; linarith
  · exact h1b0 j0 j1 j2 h
  · have := h1b0 j1 j2 j0 h
    have e1 : ((j1 : ℤ) + j2 - j0) = (-(j0 : ℤ) + j1 + j2) := by ring
    have e2 : ((j1 : ℤ) - j2 + j0) = ((j0 : ℤ) + j1 - j2) := by ring
    have e3 : (-(j1 : ℤ) + j2 + j0) = ((j0 : ℤ) - j1 + j2) := by ring
    rw [e1, e2, e3] at this; linarith
  · have := h1b0 j2 j0 j1 h
    have e1 : ((j2 : ℤ) + j0 - j1) = ((j0 : ℤ) - j1 + j2) := by ring
    have e2 : ((j2 : ℤ) - j0 + j1) = (-(j0 : ℤ) + j1 + j2) := by ring
    have e3 : (-(j2 : ℤ) + j0 + j1) = ((j0 : ℤ) + j1 - j2) := by ring
    rw [e1, e2, e3] at this; linarith
  · set θ := 2 * Real.pi * (((j0 : ℤ) + j1 - j2 : ℤ) : ℝ) / (n : ℝ)
    have hshift : ∀ (d : ℤ) (r : ℤ), (6 * d) % (3 * (n : ℤ)) = r * (n : ℤ) →
        Real.sin (2 * Real.pi * ((((j0 : ℤ) + j1 - j2) + 2 * d : ℤ) : ℝ) / (n : ℝ)) =
          Real.sin (θ + 2 * Real.pi * (r : ℝ) / 3) := by
      intro d r hm
      set k := (6 * d) / (3 * (n : ℤ))
      have hk : 6 * d = 3 * (n : ℤ) * k + r * (n : ℤ) := by
        have := Int.emod_add_mul_ediv (6 * d) (3 * (n : ℤ)); linarith
      have hkR : 6 * (d : ℝ) = 3 * (n : ℝ) * (k : ℝ) + (r : ℝ) * (n : ℝ) := by exact_mod_cast hk
      have harg : 2 * Real.pi * ((((j0 : ℤ) + j1 - j2) + 2 * d : ℤ) : ℝ) / (n : ℝ) =
          (θ + 2 * Real.pi * (r : ℝ) / 3) + (k : ℝ) * (2 * Real.pi) := by
        simp only [θ]; push_cast; field_simp [hnR]; nlinarith
      rw [harg, Real.sin_add_int_mul_two_pi]
    have eb : ((j0 : ℤ) - j1 + j2) = ((j0 : ℤ) + j1 - j2) + 2 * ((j2 : ℤ) - j1) := by ring
    have ec : (-(j0 : ℤ) + j1 + j2) = ((j0 : ℤ) + j1 - j2) + 2 * ((j2 : ℤ) - j0) := by ring
    rw [eb, ec]
    rcases h2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · rw [hshift ((j2 : ℤ) - j1) 1 (by simpa using h1), hshift ((j2 : ℤ) - j0) 2 h2']
      have := htri_sin θ
      have h1' : 2 * Real.pi * (1 : ℤ) / 3 = 2 * Real.pi / 3 := by push_cast; ring
      have h2'' : 2 * Real.pi * (2 : ℤ) / 3 = 4 * Real.pi / 3 := by push_cast; ring
      rw [h1', h2'']; linarith
    · rw [hshift ((j2 : ℤ) - j1) 2 h1, hshift ((j2 : ℤ) - j0) 1 (by simpa using h2')]
      have := htri_sin θ
      have h1' : 2 * Real.pi * (1 : ℤ) / 3 = 2 * Real.pi / 3 := by push_cast; ring
      have h2'' : 2 * Real.pi * (2 : ℤ) / 3 = 4 * Real.pi / 3 := by push_cast; ring
      rw [h1', h2'']; linarith
  · have hA : 2 * Real.pi * (((j0 : ℤ) + j1 - j2 : ℤ) : ℝ) / (n : ℝ) =
        Real.pi * (((t.1 : ℤ) + t.2.1 - t.2.2 : ℤ) : ℝ) / 30 := by
      have e0 : 60 * (j0 : ℝ) = (t.1 : ℝ) * (n : ℝ) := by exact_mod_cast h0
      have e1 : 60 * (j1 : ℝ) = (t.2.1 : ℝ) * (n : ℝ) := by exact_mod_cast h1
      have e2 : 60 * (j2 : ℝ) = (t.2.2 : ℝ) * (n : ℝ) := by exact_mod_cast h2
      push_cast; field_simp [hnR]; linarith
    have hB : 2 * Real.pi * (((j0 : ℤ) - j1 + j2 : ℤ) : ℝ) / (n : ℝ) =
        Real.pi * (((t.1 : ℤ) - t.2.1 + t.2.2 : ℤ) : ℝ) / 30 := by
      have e0 : 60 * (j0 : ℝ) = (t.1 : ℝ) * (n : ℝ) := by exact_mod_cast h0
      have e1 : 60 * (j1 : ℝ) = (t.2.1 : ℝ) * (n : ℝ) := by exact_mod_cast h1
      have e2 : 60 * (j2 : ℝ) = (t.2.2 : ℝ) * (n : ℝ) := by exact_mod_cast h2
      push_cast; field_simp [hnR]; linarith
    have hC : 2 * Real.pi * ((-(j0 : ℤ) + j1 + j2 : ℤ) : ℝ) / (n : ℝ) =
        Real.pi * ((-(t.1 : ℤ) + t.2.1 + t.2.2 : ℤ) : ℝ) / 30 := by
      have e0 : 60 * (j0 : ℝ) = (t.1 : ℝ) * (n : ℝ) := by exact_mod_cast h0
      have e1 : 60 * (j1 : ℝ) = (t.2.1 : ℝ) * (n : ℝ) := by exact_mod_cast h1
      have e2 : 60 * (j2 : ℝ) = (t.2.2 : ℝ) * (n : ℝ) := by exact_mod_cast h2
      push_cast; field_simp [hnR]; linarith
    rw [hA, hB, hC]
    exact hspor_sin0 (hspor_sound t ht)


/-! ### Part 4: Gluing exact count to quadraticTableHolds and the 7-term recurrence -/

/-- Helper: integer cast of `(R*n + 11)/12 - (L*n)/12 - 1` when `n = 120*q + r` and `n ≥ 1`. -/
lemma cast_ioo12_mod120 {n L R : ℕ} (hn : 1 ≤ n) (hLR : L < R) :
    (((R * n + 11) / 12 - (L * n) / 12 - 1 : ℕ) : ℤ) =
      10 * ((R : ℤ) - L) * ((n / 120 : ℕ) : ℤ) + countIoo12R (n % 120) L R := by
  set q := n / 120
  set r := n % 120
  have hqr : n = 120 * q + r := by omega
  have hge : (L * n) / 12 + 1 ≤ (R * n + 11) / 12 := by
    have : L * n + 12 ≤ R * n + 11 := by nlinarith
    omega
  rw [Nat.cast_sub (by omega : 1 ≤ (R * n + 11) / 12 - (L * n) / 12),
      Nat.cast_sub (by omega : (L * n) / 12 ≤ (R * n + 11) / 12)]
  unfold countIoo12R
  have hR : (R * n + 11) / 12 = 10 * R * q + (R * r + 11) / 12 := by
    rw [show R * n + 11 = (R * r + 11) + 12 * (10 * R * q) by rw [hqr]; ring,
        Nat.add_mul_div_left _ _ (by omega : 0 < 12)]; omega
  have hL : (L * n) / 12 = 10 * L * q + (L * r) / 12 := by
    rw [show L * n = L * r + 12 * (10 * L * q) by rw [hqr]; ring,
        Nat.add_mul_div_left _ _ (by omega : 0 < 12)]; omega
  rw [hR, hL]; push_cast; ring

/-- Assemble `4 * a n = 43200 * q^2 + totalVLin r * q + totalVConst r` from the component counts. -/
lemma total_vertex_formula_of_counts {n : ℕ} (hn : 3 ≤ n)
    (hBnd : (boundaryVertices n).card = 3 * n - if 12 ∣ n then 6 else 0)
    (hFin : (finiteVertices n).card + 2 * tCard = 3 + 3 * pCard + if 12 ∣ n then 3 * (n / 6 - 1) else 0)
    (hP01 : 4 * (pCard : ℤ) = (n : ℤ) ^ 2 +
      match n % 12 with
      | 0 => -104 * ((n / 12 : ℕ) : ℤ) + 20
      | 1 | 11 => -1
      | 2 | 4 | 8 | 10 => 0
      | 3 | 9 => -2 * (n : ℤ) + 1
      | 5 | 7 => 3
      | 6 => -2 * (n : ℤ)
      | _ => 0)
    (hT : (tCard : ℤ) =
      ((3 * (((8 * n + 11) / 12 - (7 * n) / 12 - 1) +
        if 2 ∣ n then ((7 * n + 11) / 12 - (2 * n) / 12 - 1) - (if 12 ∣ n then 1 else 0) else 0) -
        if 2 ∣ n then 2 else 0 : ℕ) : ℤ) +
      ((if 4 ∣ n then 3 * (((5 * n + 11) / 12 - (4 * n) / 12 - 1) +
        (((10 * n + 11) / 12 - (5 * n) / 12 - 1) - (if 12 ∣ n then 1 else 0) - (if 3 ∣ n then 1 else 0))) - 3
        else 0 : ℕ) : ℤ) +
      ((if 6 ∣ n then 3 * ((5 * n + 11) / 12 - (3 * n) / 12 - 1) else 0 : ℕ) : ℤ) -
      (if 8 ∣ n then 9 else if 4 ∣ n then 3 else 0) -
      (if 6 ∣ n then 3 else 0) +
      (if 60 ∣ n then 48 else 0)) :
    4 * (a n : ℤ) = 43200 * ((n / 120 : ℕ) : ℤ) ^ 2 + totalVLin (n % 120) * ((n / 120 : ℕ) : ℤ) + totalVConst (n % 120) := by
  set q := n / 120
  set r := n % 120
  have hqr : n = 120 * q + r := by omega
  have hqrZ : (n : ℤ) = 120 * (q : ℤ) + (r : ℤ) := by exact_mod_cast hqr
  have hd2 : (2 ∣ n) ↔ r % 2 = 0 := by omega
  have hd3 : (3 ∣ n) ↔ r % 3 = 0 := by omega
  have hd4 : (4 ∣ n) ↔ r % 4 = 0 := by omega
  have hd6 : (6 ∣ n) ↔ r % 6 = 0 := by omega
  have hd8 : (8 ∣ n) ↔ r % 8 = 0 := by omega
  have hd12 : (12 ∣ n) ↔ r % 12 = 0 := by omega
  have hd60 : (60 ∣ n) ↔ r % 60 = 0 := by omega
  have ha_eq : (a n : ℤ) = ((finiteVertices n).card : ℤ) + ((boundaryVertices n).card : ℤ) := by
    simp only [a, hn, ↓reduceIte]; push_cast; rfl
  have hBndZ : ((boundaryVertices n).card : ℤ) = 360 * (q : ℤ) + (3 * (r : ℤ) - if r % 12 = 0 then 6 else 0) := by
    rw [hBnd]
    by_cases h12 : 12 ∣ n
    · have h12r : r % 12 = 0 := hd12.mp h12
      simp only [h12, h12r, ↓reduceIte]
      have hge6 : 6 ≤ 3 * n := by omega
      rw [Nat.cast_sub hge6]; push_cast; linarith
    · have h12r : ¬(r % 12 = 0) := fun h => h12 (hd12.mpr h)
      simp only [h12, h12r, ↓reduceIte, Nat.sub_zero]; push_cast; linarith
  have hSideZ : ((if 12 ∣ n then 3 * (n / 6 - 1) else 0 : ℕ) : ℤ) =
      (if r % 12 = 0 then 60 else 0) * (q : ℤ) + (if r % 12 = 0 then 3 * (((r / 6 : ℕ) : ℤ) - 1) else 0) := by
    by_cases h12 : 12 ∣ n
    · have h12r : r % 12 = 0 := hd12.mp h12
      simp only [h12, h12r, ↓reduceIte]
      have hge1 : 1 ≤ n / 6 := by omega
      have hdiv6 : n / 6 = 20 * q + r / 6 := by omega
      rw [Nat.cast_mul, Nat.cast_sub hge1, hdiv6]; push_cast; ring
    · have h12r : ¬(r % 12 = 0) := fun h => h12 (hd12.mpr h)
      simp only [h12, h12r, ↓reduceIte]; norm_num
  have hP01Z : 4 * (pCard : ℤ) = (n : ℤ) ^ 2 + (p01Q r).1 * (q : ℤ) + (p01Q r).2 := by
    rw [hP01]
    have hrm12 : n % 12 = r % 12 := by omega
    have hr12lt : r % 12 < 12 := Nat.mod_lt r (by omega)
    rw [hrm12]
    unfold p01Q
    have hcases : r % 12 = 0 ∨ r % 12 = 1 ∨ r % 12 = 2 ∨ r % 12 = 3 ∨ r % 12 = 4 ∨ r % 12 = 5 ∨
        r % 12 = 6 ∨ r % 12 = 7 ∨ r % 12 = 8 ∨ r % 12 = 9 ∨ r % 12 = 10 ∨ r % 12 = 11 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
    · have hd : n / 12 = 10 * q + r / 12 := by omega
      have hdZ : ((n / 12 : ℕ) : ℤ) = 10 * (q : ℤ) + ((r / 12 : ℕ) : ℤ) := by exact_mod_cast hd
      change (n : ℤ) ^ 2 + (-104 * ((n / 12 : ℕ) : ℤ) + 20) = (n : ℤ) ^ 2 + (-1040) * (q : ℤ) + (-104 * ((r / 12 : ℕ) : ℤ) + 20)
      rw [hdZ]; ring
    · change (n : ℤ) ^ 2 + (-1) = (n : ℤ) ^ 2 + 0 * (q : ℤ) + (-1); ring
    · change (n : ℤ) ^ 2 + 0 = (n : ℤ) ^ 2 + 0 * (q : ℤ) + 0; ring
    · change (n : ℤ) ^ 2 + (-2 * (n : ℤ) + 1) = (n : ℤ) ^ 2 + (-240) * (q : ℤ) + (-2 * (r : ℤ) + 1); linarith
    · change (n : ℤ) ^ 2 + 0 = (n : ℤ) ^ 2 + 0 * (q : ℤ) + 0; ring
    · change (n : ℤ) ^ 2 + 3 = (n : ℤ) ^ 2 + 0 * (q : ℤ) + 3; ring
    · change (n : ℤ) ^ 2 + (-2 * (n : ℤ)) = (n : ℤ) ^ 2 + (-240) * (q : ℤ) + (-2 * (r : ℤ)); linarith
    · change (n : ℤ) ^ 2 + 3 = (n : ℤ) ^ 2 + 0 * (q : ℤ) + 3; ring
    · change (n : ℤ) ^ 2 + 0 = (n : ℤ) ^ 2 + 0 * (q : ℤ) + 0; ring
    · change (n : ℤ) ^ 2 + (-2 * (n : ℤ) + 1) = (n : ℤ) ^ 2 + (-240) * (q : ℤ) + (-2 * (r : ℤ) + 1); linarith
    · change (n : ℤ) ^ 2 + 0 = (n : ℤ) ^ 2 + 0 * (q : ℤ) + 0; ring
    · change (n : ℤ) ^ 2 + (-1) = (n : ℤ) ^ 2 + 0 * (q : ℤ) + (-1); ring
  have hI78 := cast_ioo12_mod120 (by omega : 1 ≤ n) (by omega : 7 < 8)
  have hI27 := cast_ioo12_mod120 (by omega : 1 ≤ n) (by omega : 2 < 7)
  have hI45 := cast_ioo12_mod120 (by omega : 1 ≤ n) (by omega : 4 < 5)
  have hI510 := cast_ioo12_mod120 (by omega : 1 ≤ n) (by omega : 5 < 10)
  have hI35 := cast_ioo12_mod120 (by omega : 1 ≤ n) (by omega : 3 < 5)
  have hq_def : n / 120 = q := rfl
  have hr_def : n % 120 = r := rfl
  rw [hq_def, hr_def] at hI78 hI27 hI45 hI510 hI35
  have hF1aZ : ((3 * (((8 * n + 11) / 12 - (7 * n) / 12 - 1) +
        if 2 ∣ n then ((7 * n + 11) / 12 - (2 * n) / 12 - 1) - (if 12 ∣ n then 1 else 0) else 0) -
        if 2 ∣ n then 2 else 0 : ℕ) : ℤ) =
      3 * (10 + if r % 2 = 0 then 50 else 0) * (q : ℤ) +
      (3 * (countIoo12R r 7 8 + if r % 2 = 0 then countIoo12R r 2 7 - (if r % 12 = 0 then 1 else 0) else 0) -
        if r % 2 = 0 then 2 else 0) := by
    by_cases h2 : 2 ∣ n
    · have h2r : r % 2 = 0 := hd2.mp h2
      have hn4 : 4 ≤ n := by omega
      have hge1 : (if 12 ∣ n then 1 else 0) ≤ (7 * n + 11) / 12 - (2 * n) / 12 - 1 := by split_ifs <;> omega
      have hge2 : 2 ≤ 3 * (((8 * n + 11) / 12 - (7 * n) / 12 - 1) +
          (((7 * n + 11) / 12 - (2 * n) / 12 - 1) - if 12 ∣ n then 1 else 0)) := by split_ifs <;> omega
      simp only [h2, h2r, ↓reduceIte]
      rw [Nat.cast_sub hge2, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hge1, hI78, hI27]
      by_cases h12 : 12 ∣ n
      · have h12r : r % 12 = 0 := hd12.mp h12
        simp only [h12, h12r, ↓reduceIte]; push_cast; ring
      · have h12r : ¬(r % 12 = 0) := fun h => h12 (hd12.mpr h)
        simp only [h12, h12r, ↓reduceIte]; push_cast; ring
    · have h2r : ¬(r % 2 = 0) := fun h => h2 (hd2.mpr h)
      simp only [h2, h2r, ↓reduceIte, add_zero, Nat.sub_zero, sub_zero]
      rw [Nat.cast_mul, hI78]; push_cast; ring
  have hF1bZ : ((if 4 ∣ n then 3 * (((5 * n + 11) / 12 - (4 * n) / 12 - 1) +
        (((10 * n + 11) / 12 - (5 * n) / 12 - 1) - (if 12 ∣ n then 1 else 0) - (if 3 ∣ n then 1 else 0))) - 3
        else 0 : ℕ) : ℤ) =
      (if r % 4 = 0 then 180 else 0) * (q : ℤ) +
      (if r % 4 = 0 then 3 * (countIoo12R r 4 5 + countIoo12R r 5 10 -
        (if r % 12 = 0 then 1 else 0) - (if r % 3 = 0 then 1 else 0)) - 3 else 0) := by
    by_cases h4 : 4 ∣ n
    · have h4r : r % 4 = 0 := hd4.mp h4
      have hn4 : 4 ≤ n := by omega
      have hge1 : (if 12 ∣ n then 1 else 0) ≤ (10 * n + 11) / 12 - (5 * n) / 12 - 1 := by split_ifs <;> omega
      have hge2 : (if 3 ∣ n then 1 else 0) ≤ ((10 * n + 11) / 12 - (5 * n) / 12 - 1) - (if 12 ∣ n then 1 else 0) := by
        split_ifs <;> omega
      have hge3 : 3 ≤ 3 * (((5 * n + 11) / 12 - (4 * n) / 12 - 1) +
          ((((10 * n + 11) / 12 - (5 * n) / 12 - 1) - (if 12 ∣ n then 1 else 0)) - (if 3 ∣ n then 1 else 0))) := by
        split_ifs <;> omega
      simp only [h4, h4r, ↓reduceIte]
      rw [Nat.cast_sub hge3, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hge2, Nat.cast_sub hge1, hI45, hI510]
      by_cases h12 : 12 ∣ n <;> by_cases h3 : 3 ∣ n
      · simp only [h12, h3, hd12.mp h12, hd3.mp h3, ↓reduceIte]; push_cast; ring
      · exact absurd ⟨n / 3, by omega⟩ h3
      · exact absurd ⟨n / 12, by omega⟩ h12
      · have h12r : ¬(r % 12 = 0) := fun h => h12 (hd12.mpr h)
        have h3r : ¬(r % 3 = 0) := fun h => h3 (hd3.mpr h)
        simp only [h12, h3, h12r, h3r, ↓reduceIte]; push_cast; ring
    · have h4r : ¬(r % 4 = 0) := fun h => h4 (hd4.mpr h)
      simp only [h4, h4r, ↓reduceIte]; norm_num
  have hF2Z : ((if 6 ∣ n then 3 * ((5 * n + 11) / 12 - (3 * n) / 12 - 1) else 0 : ℕ) : ℤ) =
      (if r % 6 = 0 then 60 else 0) * (q : ℤ) + (if r % 6 = 0 then 3 * countIoo12R r 3 5 else 0) := by
    by_cases h6 : 6 ∣ n
    · have h6r : r % 6 = 0 := hd6.mp h6
      simp only [h6, h6r, ↓reduceIte]
      rw [Nat.cast_mul, hI35]; push_cast; ring
    · have h6r : ¬(r % 6 = 0) := fun h => h6 (hd6.mpr h)
      simp only [h6, h6r, ↓reduceIte]; norm_num
  have hFinZ : ((finiteVertices n).card : ℤ) + 2 * (tCard : ℤ) =
      3 + 3 * (pCard : ℤ) + ((if 12 ∣ n then 3 * (n / 6 - 1) else 0 : ℕ) : ℤ) := by exact_mod_cast hFin
  rw [hF1aZ, hF1bZ, hF2Z] at hT
  simp only [hd8, hd4, hd6, hd60] at hT
  unfold totalVLin totalVConst
  dsimp only
  by_cases hr4 : r % 4 = 0 <;> simp only [hr4, ↓reduceIte] at hT ⊢ <;>
    linear_combination 4 * ha_eq + 4 * hFinZ + 4 * hBndZ + 3 * hP01Z + 4 * hSideZ - 8 * hT +
      3 * ((n : ℤ) + 120 * (q : ℤ) + (r : ℤ)) * hqrZ

/-- Derive `quadraticTableHolds` for ALL `n ≥ 3` and the 7-term recurrence for ALL `n > 78`. -/
lemma main_of_total_formula
    (htot : ∀ n : ℕ, 3 ≤ n →
      4 * (a n : ℤ) = 43200 * ((n / 120 : ℕ) : ℤ) ^ 2 + totalVLin (n % 120) * ((n / 120 : ℕ) : ℤ) + totalVConst (n % 120))
    (hrows : (List.range 120).all (fun r =>
      quadraticRows.all fun row =>
        if !(row.residues.elem (r % row.modulus)) then true else
        totalVLin r == 720 * (r : ℤ) + 120 * row.linear &&
        totalVConst r == 3 * (r : ℤ) ^ 2 + row.linear * (r : ℤ) + row.constant) = true)
    (hrec : (List.range 120).all (fun r =>
      let r4 := (r + 116) % 120
      let r12 := (r + 108) % 120
      let r16 := (r + 104) % 120
      let r60 := (r + 60) % 120
      let r64 := (r + 56) % 120
      let r72 := (r + 48) % 120
      let r76 := (r + 44) % 120
      let b0 := rowLinear120 r; let b4 := rowLinear120 r4; let b12 := rowLinear120 r12; let b16 := rowLinear120 r16
      let b60 := rowLinear120 r60; let b64 := rowLinear120 r64; let b72 := rowLinear120 r72; let b76 := rowLinear120 r76
      let c0 := rowConst120 r; let c4 := rowConst120 r4; let c12 := rowConst120 r12; let c16 := rowConst120 r16
      let c60 := rowConst120 r60; let c64 := rowConst120 r64; let c72 := rowConst120 r72; let c76 := rowConst120 r76
      (b0 == -(b4 - 24) + (b12 - 72) + (b16 - 96) + (b60 - 360) + (b64 - 384) - (b72 - 432) - (b76 - 456)) &&
      (c0 == 8640 - (48 - 4 * b4 + c4) + (432 - 12 * b12 + c12) + (768 - 16 * b16 + c16) +
        (10800 - 60 * b60 + c60) + (12288 - 64 * b64 + c64) - (15552 - 72 * b72 + c72) - (17328 - 76 * b76 + c76)) &&
      quadraticRows.any (fun row => row.residues.elem (r % row.modulus)) &&
      (totalVLin r == 720 * (r : ℤ) + 120 * b0) &&
      (totalVConst r == 3 * (r : ℤ) ^ 2 + b0 * (r : ℤ) + c0)) = true) :
    (∀ n : ℕ, 78 < n →
      (a n : ℤ) = 2160 - (a (n - 4) : ℤ) + (a (n - 12) : ℤ) +
        (a (n - 16) : ℤ) + (a (n - 60) : ℤ) + (a (n - 64) : ℤ) -
        (a (n - 72) : ℤ) - (a (n - 76) : ℤ)) ∧
    (∀ n : ℕ, 3 ≤ n → n ≤ 800 → quadraticTableHolds n) := by
  have hmod_dvd : ∀ row ∈ quadraticRows, row.modulus ∣ 120 := by decide
  have hpoly : ∀ n : ℕ, 3 ≤ n →
      4 * (a n : ℤ) = 3 * (n : ℤ) ^ 2 + rowLinear120 (n % 120) * (n : ℤ) + rowConst120 (n % 120) := by
    intro n hn
    set r := n % 120
    set q := n / 120
    have hr120 : r < 120 := Nat.mod_lt n (by omega)
    have hqrZ : (n : ℤ) = 120 * (q : ℤ) + (r : ℤ) := by exact_mod_cast (show n = 120 * q + r by omega)
    have hrec_r := List.all_eq_true.mp hrec r (List.mem_range.mpr hr120)
    simp only [Bool.and_eq_true, beq_iff_eq] at hrec_r
    have hL : totalVLin r = 720 * (r : ℤ) + 120 * rowLinear120 r := hrec_r.1.2
    have hC : totalVConst r = 3 * (r : ℤ) ^ 2 + rowLinear120 r * (r : ℤ) + rowConst120 r := hrec_r.2
    have hf := htot n hn
    change 4 * (a n : ℤ) = 43200 * (q : ℤ) ^ 2 + totalVLin r * (q : ℤ) + totalVConst r at hf
    rw [hL, hC] at hf
    rw [hf, hqrZ]; ring
  constructor
  · intro n hn
    set r := n % 120
    have hr120 : r < 120 := Nat.mod_lt n (by omega)
    have hrec_r := List.all_eq_true.mp hrec r (List.mem_range.mpr hr120)
    simp only [Bool.and_eq_true, beq_iff_eq] at hrec_r
    have hb := hrec_r.1.1.1.1
    have hc := hrec_r.1.1.1.2
    have hsub_mod : ∀ d : ℕ, d ≤ 76 → (n - d) % 120 = (r + (120 - d)) % 120 := by
      intro d hd; omega
    have h0 := hpoly n (by omega)
    have h4 := hpoly (n - 4) (by omega)
    have h12 := hpoly (n - 12) (by omega)
    have h16 := hpoly (n - 16) (by omega)
    have h60 := hpoly (n - 60) (by omega)
    have h64 := hpoly (n - 64) (by omega)
    have h72 := hpoly (n - 72) (by omega)
    have h76 := hpoly (n - 76) (by omega)
    rw [hsub_mod 4 (by omega)] at h4
    rw [hsub_mod 12 (by omega)] at h12
    rw [hsub_mod 16 (by omega)] at h16
    rw [hsub_mod 60 (by omega)] at h60
    rw [hsub_mod 64 (by omega)] at h64
    rw [hsub_mod 72 (by omega)] at h72
    rw [hsub_mod 76 (by omega)] at h76
    norm_num only at h4 h12 h16 h60 h64 h72 h76
    have hc4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
    have hc12 : ((n - 12 : ℕ) : ℤ) = (n : ℤ) - 12 := by omega
    have hc16 : ((n - 16 : ℕ) : ℤ) = (n : ℤ) - 16 := by omega
    have hc60 : ((n - 60 : ℕ) : ℤ) = (n : ℤ) - 60 := by omega
    have hc64 : ((n - 64 : ℕ) : ℤ) = (n : ℤ) - 64 := by omega
    have hc72 : ((n - 72 : ℕ) : ℤ) = (n : ℤ) - 72 := by omega
    have hc76 : ((n - 76 : ℕ) : ℤ) = (n : ℤ) - 76 := by omega
    rw [hc4] at h4; rw [hc12] at h12; rw [hc16] at h16; rw [hc60] at h60
    rw [hc64] at h64; rw [hc72] at h72; rw [hc76] at h76
    change 4 * (a n : ℤ) = 3 * (n : ℤ) ^ 2 + rowLinear120 r * (n : ℤ) + rowConst120 r at h0
    have h4x : 4 * ((a n : ℤ) - (2160 - (a (n - 4) : ℤ) + (a (n - 12) : ℤ) +
        (a (n - 16) : ℤ) + (a (n - 60) : ℤ) + (a (n - 64) : ℤ) -
        (a (n - 72) : ℤ) - (a (n - 76) : ℤ))) = 0 := by
      linear_combination h0 + h4 - h12 - h16 - h60 - h64 + h72 + h76 + (n : ℤ) * hb + hc
    linarith
  · intro n hn _ row hrow hres
    set r := n % 120
    set q := n / 120
    have hr120 : r < 120 := Nat.mod_lt n (by omega)
    have hqrZ : (n : ℤ) = 120 * (q : ℤ) + (r : ℤ) := by exact_mod_cast (show n = 120 * q + r by omega)
    have hdvd := hmod_dvd row hrow
    have hmod_eq : r % row.modulus = n % row.modulus := by
      rcases hdvd with ⟨k, hk⟩
      have h1 : n = r + (k * q) * row.modulus := by
        have : n = 120 * q + r := by omega
        nlinarith
      rw [h1, Nat.add_mul_mod_self_right]
    have hrows_r := List.all_eq_true.mp (List.all_eq_true.mp hrows r (List.mem_range.mpr hr120)) row hrow
    have helem : row.residues.elem (r % row.modulus) = true := by
      rw [hmod_eq, List.elem_eq_mem]; exact decide_eq_true hres
    rw [helem] at hrows_r
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hrows_r
    have hf := htot n hn
    change 4 * (a n : ℤ) = 43200 * (q : ℤ) ^ 2 + totalVLin r * (q : ℤ) + totalVConst r at hf
    rw [hrows_r.1, hrows_r.2] at hf
    rw [hf, hqrZ]; ring


end A338123Class


namespace A338123Main

open OMA.S_oeis_a338123 A338123CJ A338123Geom A338123P01 A338123Spor A338123Fams A338123Class

theorem tripleOffSet_eq_union {n : ℕ} (hn : 3 ≤ n) :
    tripleOffSet n = Fam1aSet n ∪ Fam1bSet n ∪ Fam2Set n ∪ SporSet n := by
  have hn0 : 0 < n := by omega
  ext ⟨j0, j1, j2⟩
  rw [tripleOffSet, Finset.mem_filter, Finset.mem_union, Finset.mem_union, Finset.mem_union,
      Fam1aSet, Fam1bSet, Fam2Set, SporSet,
      Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, offTriple]
  constructor
  · rintro ⟨h01, h12, h20, hsin⟩
    have ht : offTriple n j0.val j1.val j2.val := ⟨h01, h12, h20⟩
    have hcls := sin_sum_three_classification hn0
      ((j0.val : ℤ) + j1.val - j2.val) ((j0.val : ℤ) - j1.val + j2.val) (-(j0.val : ℤ) + j1.val + j2.val) hsin
    have hfam : isFam1a n j0.val j1.val j2.val ∨ isFam1b n j0.val j1.val j2.val ∨
        isFam2 n j0.val j1.val j2.val ∨ isSpor n j0.val j1.val j2.val := by
      rcases hcls with ha | hb | hc | h33 | h60
      · rcases case_i_implies_1a_or_1b hn0 hsin (Or.inl ha) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases case_i_implies_1a_or_1b hn0 hsin (Or.inr (Or.inl hb)) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases case_i_implies_1a_or_1b hn0 hsin (Or.inr (Or.inr hc)) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (case_ii_implies_2 hn0 j0.isLt j1.isLt j2.isLt ht h33)))
      · exact case_iii_implies_fams hn0 j0.isLt j1.isLt j2.isLt ht hsin h60
          sin_pi_div_30_eq_sgn_mul sin30_triples_classify offsideCross_scale spor48_mem_of_isSpor359
    rcases hfam with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨ht, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨ht, h⟩))
    · exact Or.inl (Or.inr ⟨ht, h⟩)
    · exact Or.inr ⟨ht, h⟩
  · rintro (((⟨ht, h⟩ | ⟨ht, h⟩) | ⟨ht, h⟩) | ⟨ht, h⟩)
    · refine ⟨ht.1, ht.2.1, ht.2.2, fams_implies_sin_sum_zero hn0
        (fun t ht' => (spor48List_sound t ht').2.2.2.2.2.2.2) sin_sum_zero_of_isSpor359 (Or.inl h)⟩
    · refine ⟨ht.1, ht.2.1, ht.2.2, fams_implies_sin_sum_zero hn0
        (fun t ht' => (spor48List_sound t ht').2.2.2.2.2.2.2) sin_sum_zero_of_isSpor359 (Or.inr (Or.inl h))⟩
    · refine ⟨ht.1, ht.2.1, ht.2.2, fams_implies_sin_sum_zero hn0
        (fun t ht' => (spor48List_sound t ht').2.2.2.2.2.2.2) sin_sum_zero_of_isSpor359 (Or.inr (Or.inr (Or.inl h)))⟩
    · refine ⟨ht.1, ht.2.1, ht.2.2, fams_implies_sin_sum_zero hn0
        (fun t ht' => (spor48List_sound t ht').2.2.2.2.2.2.2) sin_sum_zero_of_isSpor359 (Or.inr (Or.inr (Or.inr h)))⟩

theorem total_vertex_formula (n : ℕ) (hn : 3 ≤ n) :
    4 * (a n : ℤ) = 43200 * ((n / 120 : ℕ) : ℤ) ^ 2 +
      totalVLin (n % 120) * ((n / 120 : ℕ) : ℤ) + totalVConst (n % 120) := by
  have hspor_sd : ∀ t ∈ spor48List, t.1 < 60 ∧ t.2.1 < 60 ∧ t.2.2 < 60 ∧
      offsideCross 60 t.1 t.2.1 ∧ offsideCross 60 t.2.1 t.2.2 ∧ offsideCross 60 t.2.2 t.1 := by
    intro t ht
    have h := spor48List_sound t ht
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  have hT : ((tripleOffSet n).card : ℤ) =
      ((3 * (((8 * n + 11) / 12 - (7 * n) / 12 - 1) +
        if 2 ∣ n then ((7 * n + 11) / 12 - (2 * n) / 12 - 1) - (if 12 ∣ n then 1 else 0) else 0) -
        if 2 ∣ n then 2 else 0 : ℕ) : ℤ) +
      ((if 4 ∣ n then 3 * (((5 * n + 11) / 12 - (4 * n) / 12 - 1) +
        (((10 * n + 11) / 12 - (5 * n) / 12 - 1) - (if 12 ∣ n then 1 else 0) - (if 3 ∣ n then 1 else 0))) - 3
        else 0 : ℕ) : ℤ) +
      ((if 6 ∣ n then 3 * ((5 * n + 11) / 12 - (3 * n) / 12 - 1) else 0 : ℕ) : ℤ) -
      (if 8 ∣ n then 9 else if 4 ∣ n then 3 else 0) -
      (if 6 ∣ n then 3 else 0) +
      (if 60 ∣ n then 48 else 0) := by
    rw [tripleOffSet_eq_union hn, unionFams_card hn hspor_sd,
        Fam1aSet_card hn, Fam1a0Set_card hn, Fam1bSet_card hn, Fam1b0Set_card hn, Fam2Set_card hn]
    have h1b_eq : (if 4 ∣ n then 3 * (if 4 ∣ n then
        ((5 * n + 11) / 12 - (4 * n) / 12 - 1) +
        (((10 * n + 11) / 12 - (5 * n) / 12 - 1) - (if 12 ∣ n then 1 else 0) - (if 3 ∣ n then 1 else 0))
        else 0) - 3 else 0) =
        (if 4 ∣ n then 3 * (((5 * n + 11) / 12 - (4 * n) / 12 - 1) +
        (((10 * n + 11) / 12 - (5 * n) / 12 - 1) - (if 12 ∣ n then 1 else 0) - (if 3 ∣ n then 1 else 0))) - 3
        else 0) := by
      by_cases h4 : 4 ∣ n <;> simp [h4]
    rw [h1b_eq]
  have hBnd : (boundaryVertices n).card = 3 * n - if 12 ∣ n then 6 else 0 := by
    rw [boundaryVertices_card hn]; split_ifs <;> omega
  exact total_vertex_formula_of_counts hn hBnd (finiteVertices_card_decomp hn)
    (p01OffSet_card hn) hT

end A338123Main

theorem OMA.solution : type_of% @OMA.S_oeis_a338123.main :=
  A338123Class.main_of_total_formula A338123Main.total_vertex_formula
    A338123Fams.checkRowsMatchB_eq_true A338123Fams.checkRecurrenceB_eq_true

import OMAReductions.R_Erdos976_erdos_976_variants_tenenbaum_R1_H2_R1_H3_R1

/-!
Proof of `OMA.R_Erdos976_erdos_976_variants_tenenbaum_R1_H2_R1_H3_R1.H2`.

Given an irreducible integer polynomial `f` of degree at least `2`, its rational image is coprime
to its derivative, yielding an integer Bezout identity `A * f + B * f' = D` with `0 < D`.
Setting `M = D * f.natDegree.factorial`, for each residue class `a : Fin M` we form the shifted
polynomial `g_a(u) = f(a + M * u)` and take its content `c a` and primitive part `R a`.
Then `R a` is irreducible of degree `f.natDegree`. For primes `p > f.natDegree`, the reduction of
`R a` modulo `p` is nonzero of degree at most `f.natDegree < p`, so it has fewer than `p` roots.
For primes `p ≤ f.natDegree`, we have `p * D ∣ M`, so `v_p(M) ≥ v_p(D) + 1`; the Bezout identity
bounds the `p`-adic valuation of `c a` by `v_p(M) + v_p(D)`, while every coefficient of `g_a` of
index `j ≥ 2` is divisible by `M^j`, forcing `p ∣ (R a).coeff j` for all `j ≥ 2`. Hence the
reduction of `R a` modulo `p` has degree at most `1 < p`, so `R a` has no fixed prime divisor.
-/

namespace OMAProof.Erdos976FixedPrime

open Polynomial Finset

private lemma dvd_right_of_pow_dvd_mul {p : ℕ} (hp : p.Prime) {x y : ℤ} :
    ∀ n : ℕ, (p : ℤ) ^ n ∣ x * y → ¬ (p : ℤ) ^ n ∣ x → (p : ℤ) ∣ y := by
  intro n
  induction n generalizing x with
  | zero =>
    intro _ hnx
    exact (hnx (one_dvd x)).elim
  | succ n ih =>
    intro hxy hnx
    by_cases hpy : (p : ℤ) ∣ y
    · exact hpy
    · have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hpxy : (p : ℤ) ∣ x * y := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) hxy
      have hpx : (p : ℤ) ∣ x := (hpz.dvd_or_dvd hpxy).resolve_right hpy
      obtain ⟨x', rfl⟩ := hpx
      have hxy' : (p : ℤ) ^ n ∣ x' * y := by
        rw [pow_succ', mul_assoc] at hxy
        exact (mul_dvd_mul_iff_left hpz.ne_zero).mp hxy
      have hnx' : ¬ (p : ℤ) ^ n ∣ x' := by
        intro h
        apply hnx
        rw [pow_succ']
        exact mul_dvd_mul_left (p : ℤ) h
      exact ih hxy' hnx'

private lemma clear_denom_poly (P : ℚ[X]) :
    ∃ (d : ℕ) (P₀ : ℤ[X]), 0 < d ∧
      C (d : ℚ) * P = P₀.map (Int.castRingHom ℚ) := by
  classical
  let d : ℕ := ∏ i ∈ P.support, (P.coeff i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (P.coeff i).pos
  have hdvd : ∀ i, (P.coeff i).den ∣ d := by
    intro i
    by_cases hi : i ∈ P.support
    · exact Finset.dvd_prod_of_mem _ hi
    · have h0 : P.coeff i = 0 := notMem_support_iff.mp hi
      rw [h0]
      simp
  let P₀ : ℤ[X] := ∑ i ∈ P.support,
    C ((P.coeff i).num * ((d / (P.coeff i).den : ℕ) : ℤ)) * X ^ i
  refine ⟨d, P₀, hd, ?_⟩
  ext i
  rw [coeff_C_mul, coeff_map, Int.coe_castRingHom]
  dsimp only [P₀]
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hi
  · push_cast
    have hmul : ((P.coeff i).den : ℚ) * ((d / (P.coeff i).den : ℕ) : ℚ) = (d : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' (hdvd i)
    have hq : (P.coeff i) * ((P.coeff i).den : ℚ) = ((P.coeff i).num : ℚ) :=
      Rat.mul_den_eq_num (P.coeff i)
    calc
      (d : ℚ) * P.coeff i = ((P.coeff i).den : ℚ) * ((d / (P.coeff i).den : ℕ) : ℚ) * P.coeff i := by
        rw [hmul]
      _ = (P.coeff i * ((P.coeff i).den : ℚ)) * ((d / (P.coeff i).den : ℕ) : ℚ) := by ring
      _ = ((P.coeff i).num : ℚ) * ((d / (P.coeff i).den : ℕ) : ℚ) := by rw [hq]
  · have h0 : P.coeff i = 0 := notMem_support_iff.mp hi
    simp [h0]

lemma bezout_derivative (f : ℤ[X]) (hf : Irreducible f) (hdeg : 2 ≤ f.natDegree) :
    ∃ (D : ℕ) (A B : ℤ[X]), 0 < D ∧ A * f + B * derivative f = C (D : ℤ) := by
  let F : ℚ[X] := f.map (Int.castRingHom ℚ)
  have hF_irr : Irreducible F :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hf.isPrimitive (by omega))).mp hf
  have hF_deg : F.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective f
  have hderiv_ne : derivative F ≠ 0 := by
    intro h0
    have hle := derivative_eq_zero.mp h0
    omega
  have hnotdvd : ¬ F ∣ derivative F := by
    intro hdvd
    have hle := natDegree_le_of_dvd hdvd hderiv_ne
    have hlt := natDegree_derivative_lt (show F.natDegree ≠ 0 by omega)
    omega
  have hcop : IsCoprime F (derivative F) :=
    (hF_irr.coprime_iff_not_dvd).mpr hnotdvd
  obtain ⟨U, V, hUV⟩ := hcop
  obtain ⟨d₁, A₁, hd₁, hA₁⟩ := clear_denom_poly U
  obtain ⟨d₂, B₁, hd₂, hB₁⟩ := clear_denom_poly V
  refine ⟨d₁ * d₂, C (d₂ : ℤ) * A₁, C (d₁ : ℤ) * B₁, Nat.mul_pos hd₁ hd₂, ?_⟩
  apply map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom,
    ← Polynomial.derivative_map, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  change C (d₂ : ℚ) * A₁.map (Int.castRingHom ℚ) * F +
      C (d₁ : ℚ) * B₁.map (Int.castRingHom ℚ) * derivative F = C ((d₁ : ℚ) * (d₂ : ℚ))
  rw [← hA₁, ← hB₁]
  calc
    C (d₂ : ℚ) * (C (d₁ : ℚ) * U) * F + C (d₁ : ℚ) * (C (d₂ : ℚ) * V) * derivative F
        = C ((d₁ : ℚ) * (d₂ : ℚ)) * (U * F + V * derivative F) := by
          simp only [map_mul]; ring
    _ = C ((d₁ : ℚ) * (d₂ : ℚ)) := by rw [hUV, mul_one]

private lemma pow_dvd_comp_linear_coeff (a M : ℤ) :
    ∀ (P : ℤ[X]) (j : ℕ), M ^ j ∣ (P.comp (C a + C M * X)).coeff j := by
  have hpow : ∀ (n j : ℕ), M ^ j ∣ ((C a + C M * X) ^ n).coeff j := by
    intro n
    induction n with
    | zero =>
      intro j
      cases j with
      | zero => simp
      | succ j => simp [coeff_one]
    | succ n ih =>
      intro j
      rw [pow_succ, mul_add, coeff_add, coeff_mul_C]
      apply dvd_add
      · exact dvd_mul_of_dvd_left (ih j) a
      · cases j with
        | zero => simp [← mul_assoc]
        | succ j =>
          rw [← mul_assoc, coeff_mul_X, pow_succ, coeff_mul_C]
          exact mul_dvd_mul (ih j) (dvd_refl M)
  intro P
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    intro j
    rw [add_comp, coeff_add]
    exact dvd_add (ihp j) (ihq j)
  | monomial n r =>
    intro j
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul]
    exact dvd_mul_of_dvd_right (hpow n j) r

private lemma comp_linear_coeff_zero (f : ℤ[X]) (a M : ℤ) :
    (f.comp (C a + C M * X)).coeff 0 = f.eval a := by
  rw [coeff_zero_eq_eval_zero, eval_comp]
  simp

private lemma comp_linear_coeff_one (f : ℤ[X]) (a M : ℤ) :
    (f.comp (C a + C M * X)).coeff 1 = M * (derivative f).eval a := by
  have h : (derivative (f.comp (C a + C M * X))).eval 0 = (f.comp (C a + C M * X)).coeff 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  rw [← h, derivative_comp, derivative_add, derivative_C, zero_add, derivative_mul,
    derivative_C, zero_mul, zero_add, derivative_X, mul_one, eval_mul, eval_comp]
  simp

private lemma count_roots_le_natDegree (Q : ℤ[X]) {p : ℕ} (hp : p.Prime)
    (hQp : Q.map (Int.castRingHom (ZMod p)) ≠ 0) :
    Nat.count (fun u : ℕ => (p : ℤ) ∣ Q.eval (u : ℤ)) p ≤
      (Q.map (Int.castRingHom (ZMod p))).natDegree := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let Qp : (ZMod p)[X] := Q.map (Int.castRingHom (ZMod p))
  rw [Nat.count_eq_card_filter_range]
  let S := (Finset.range p).filter (fun u : ℕ => (p : ℤ) ∣ Q.eval (u : ℤ))
  have hinj : Set.InjOn (fun u : ℕ => (u : ZMod p)) S := by
    intro u hu v hv huv
    have hu' : u < p := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
    have hv' : v < p := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    have hval := congrArg ZMod.val huv
    rw [ZMod.val_natCast_of_lt hu', ZMod.val_natCast_of_lt hv'] at hval
    exact hval
  have hsub : S.image (fun u : ℕ => (u : ZMod p)) ⊆ Qp.roots.toFinset := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have hdvd : (p : ℤ) ∣ Q.eval (u : ℤ) := (Finset.mem_filter.mp hu).2
    rw [Multiset.mem_toFinset, mem_roots hQp, IsRoot.def]
    have hev : Qp.eval (u : ZMod p) = Int.castRingHom (ZMod p) (Q.eval (u : ℤ)) := by
      dsimp only [Qp]
      rw [eval_map, ← eval₂_hom (p := Q) (Int.castRingHom (ZMod p)) (u : ℤ)]
      simp
    rw [hev, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdvd
  calc
    S.card = (S.image (fun u : ℕ => (u : ZMod p))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Qp.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Qp.roots.card := Multiset.toFinset_card_le _
    _ ≤ Qp.natDegree := card_roots' Qp

private lemma map_primPart_ne_zero (Q : ℤ[X]) (hQ : Q.IsPrimitive) {p : ℕ} (hp : p.Prime) :
    Q.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h0
  have hcontent : Q.content = 1 := isPrimitive_iff_content_eq_one.mp hQ
  have hdiv : ∀ i, (p : ℤ) ∣ Q.coeff i := by
    intro i
    have hci : (Q.map (Int.castRingHom (ZMod p))).coeff i = 0 := by rw [h0]; simp
    rw [coeff_map, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd] at hci
    exact hci
  have hp_dvd_c : (p : ℤ) ∣ Q.content := Finset.dvd_gcd fun i _ => hdiv i
  rw [hcontent] at hp_dvd_c
  exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one hp_dvd_c

private lemma natDegree_map_zmod_le_one {Q : ℤ[X]} {p : ℕ}
    (hcoeff : ∀ j, 2 ≤ j → (p : ℤ) ∣ Q.coeff j) :
    (Q.map (Int.castRingHom (ZMod p))).natDegree ≤ 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_map, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hcoeff j (by omega)

lemma no_fixed_prime_divisor {f A B : ℤ[X]} {D M : ℕ} (hD : 0 < D) (hM : 0 < M)
    (hM_eq : M = D * f.natDegree.factorial)
    (hAB : A * f + B * derivative f = C (D : ℤ))
    (a : ℕ) {p : ℕ} (hp : p.Prime)
    (hR_deg : (f.comp (C (a : ℤ) + C (M : ℤ) * X)).primPart.natDegree = f.natDegree) :
    Nat.count (fun u : ℕ => (p : ℤ) ∣ (f.comp (C (a : ℤ) + C (M : ℤ) * X)).primPart.eval (u : ℤ)) p < p := by
  let g : ℤ[X] := f.comp (C (a : ℤ) + C (M : ℤ) * X)
  change g.primPart.natDegree = f.natDegree at hR_deg
  change Nat.count (fun u : ℕ => (p : ℤ) ∣ g.primPart.eval (u : ℤ)) p < p
  have hg_eq : C g.content * g.primPart = g := (eq_C_content_mul_primPart g).symm
  have hR_prim : g.primPart.IsPrimitive := isPrimitive_primPart g
  have hQp_ne := map_primPart_ne_zero g.primPart hR_prim hp
  have hcnt := count_roots_le_natDegree g.primPart hp hQp_ne
  by_cases hlt : f.natDegree < p
  · calc
      Nat.count (fun u : ℕ => (p : ℤ) ∣ g.primPart.eval (u : ℤ)) p
          ≤ (g.primPart.map (Int.castRingHom (ZMod p))).natDegree := hcnt
      _ ≤ g.primPart.natDegree := natDegree_map_le
      _ < p := hR_deg.symm ▸ hlt
  · push Not at hlt
    have hp_dvd_fact : p ∣ f.natDegree.factorial := Nat.dvd_factorial hp.pos hlt
    have hpD_dvd_M : p * D ∣ M := by
      rw [hM_eq, mul_comm]
      exact Nat.mul_dvd_mul_left D hp_dvd_fact
    let k : ℕ := D.factorization p
    let m : ℕ := M.factorization p
    have hkm : k + 1 ≤ m := by
      have h1 : (p * D).factorization p ≤ M.factorization p :=
        (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero hp.ne_zero hD.ne') hM.ne').mpr hpD_dvd_M p
      rw [Nat.factorization_mul hp.ne_zero hD.ne', Finsupp.add_apply, hp.factorization_self] at h1
      omega
    have hpm_dvd_M : (p : ℤ) ^ m ∣ (M : ℤ) := by exact_mod_cast Nat.ordProj_dvd M p
    have hpm1_ndvd_M : ¬ (p : ℤ) ^ (m + 1) ∣ (M : ℤ) := by
      intro h
      exact Nat.pow_succ_factorization_not_dvd hM.ne' hp (by exact_mod_cast h)
    have hpk1_ndvd_D : ¬ (p : ℤ) ^ (k + 1) ∣ (D : ℤ) := by
      intro h
      exact Nat.pow_succ_factorization_not_dvd hD.ne' hp (by exact_mod_cast h)
    have heval_AB : A.eval (a : ℤ) * f.eval (a : ℤ) +
        B.eval (a : ℤ) * (derivative f).eval (a : ℤ) = (D : ℤ) := by
      have h1 := congrArg (fun P => P.eval (a : ℤ)) hAB
      simpa only [eval_add, eval_mul, eval_C] using h1
    have hnot_both : ¬ ((p : ℤ) ^ (k + 1) ∣ f.eval (a : ℤ) ∧
        (p : ℤ) ^ (k + 1) ∣ (derivative f).eval (a : ℤ)) := by
      intro ⟨h1, h2⟩
      apply hpk1_ndvd_D
      rw [← heval_AB]
      exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
    have hnc : ¬ (p : ℤ) ^ (m + k + 1) ∣ g.content := by
      intro hc_dvd
      have hdiv_coeff : ∀ j, g.content ∣ g.coeff j := fun j => content_dvd_coeff j
      by_cases hf0 : (p : ℤ) ^ (k + 1) ∣ f.eval (a : ℤ)
      · have hndf : ¬ (p : ℤ) ^ (k + 1) ∣ (derivative f).eval (a : ℤ) :=
          fun h => hnot_both ⟨hf0, h⟩
        have hd1 : (p : ℤ) ^ (m + k + 1) ∣ (M : ℤ) * (derivative f).eval (a : ℤ) := by
          rw [← comp_linear_coeff_one f (a : ℤ) (M : ℤ)]
          exact dvd_trans hc_dvd (hdiv_coeff 1)
        obtain ⟨M', hM'⟩ := hpm_dvd_M
        have hnpM' : ¬ (p : ℤ) ∣ M' := by
          intro hpM'
          apply hpm1_ndvd_M
          rw [hM', pow_succ]
          exact mul_dvd_mul_left ((p : ℤ) ^ m) hpM'
        have hdk : (p : ℤ) ^ (k + 1) ∣ M' * (derivative f).eval (a : ℤ) := by
          rw [hM', mul_assoc, show m + k + 1 = m + (k + 1) by omega, pow_add] at hd1
          exact (mul_dvd_mul_iff_left (pow_ne_zero m (by exact_mod_cast hp.ne_zero))).mp hd1
        have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have hcopM' : IsCoprime ((p : ℤ) ^ (k + 1)) M' :=
          (hpz.coprime_iff_not_dvd.mpr hnpM').pow_left
        exact hndf (hcopM'.dvd_of_dvd_mul_left hdk)
      · have hd0 : (p : ℤ) ^ (k + 1) ∣ f.eval (a : ℤ) := by
          rw [← comp_linear_coeff_zero f (a : ℤ) (M : ℤ)]
          have hle_pow : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ (m + k + 1) :=
            pow_dvd_pow (p : ℤ) (by omega)
          exact dvd_trans hle_pow (dvd_trans hc_dvd (hdiv_coeff 0))
        exact hf0 hd0
    have hcoeff : ∀ j, 2 ≤ j → (p : ℤ) ∣ g.primPart.coeff j := by
      intro j hj
      have hMj : (M : ℤ) ^ j ∣ g.coeff j := pow_dvd_comp_linear_coeff (a : ℤ) (M : ℤ) f j
      have hpjm : (p : ℤ) ^ (m + k + 1) ∣ (M : ℤ) ^ j := by
        calc
          (p : ℤ) ^ (m + k + 1) ∣ (p : ℤ) ^ (m * j) := pow_dvd_pow (p : ℤ) (by nlinarith)
          _ = ((p : ℤ) ^ m) ^ j := pow_mul (p : ℤ) m j
          _ ∣ (M : ℤ) ^ j := pow_dvd_pow_of_dvd hpm_dvd_M j
      have hmul_dvd : (p : ℤ) ^ (m + k + 1) ∣ g.content * g.primPart.coeff j := by
        rw [← coeff_C_mul, hg_eq]
        exact dvd_trans hpjm hMj
      exact dvd_right_of_pow_dvd_mul hp (m + k + 1) hmul_dvd hnc
    have hdeg1 := natDegree_map_zmod_le_one hcoeff
    exact lt_of_le_of_lt (hcnt.trans hdeg1) hp.one_lt

end OMAProof.Erdos976FixedPrime

theorem OMA.solution : OMA.R_Erdos976_erdos_976_variants_tenenbaum_R1_H2_R1_H3_R1.H2 := by
  open Polynomial in
  intro f hf hdeg
  obtain ⟨D, A, B, hD, hAB⟩ := OMAProof.Erdos976FixedPrime.bezout_derivative f hf hdeg
  let M : ℕ := D * f.natDegree.factorial
  have hM : 0 < M := Nat.mul_pos hD (Nat.factorial_pos _)
  let g (a : Fin M) : ℤ[X] := f.comp (C (a.val : ℤ) + C (M : ℤ) * X)
  refine ⟨M, hM, fun a => (g a).primPart, fun a => (g a).content, ?_⟩
  intro a
  have hlin_deg : (C (a.val : ℤ) + C (M : ℤ) * X).natDegree = 1 := by
    have hM0 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    have h1 : (C (M : ℤ) * X).natDegree = 1 := by
      rw [natDegree_C_mul hM0, natDegree_X]
    rw [add_comm, natDegree_add_eq_left_of_natDegree_lt]
    · exact h1
    · rw [natDegree_C, h1]
      omega
  have hg_deg : (g a).natDegree = f.natDegree := by
    dsimp only [g]
    rw [natDegree_comp, hlin_deg, mul_one]
  have hg_ne : g a ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hg_deg
    omega
  have hg_eq : C (g a).content * (g a).primPart = g a := (eq_C_content_mul_primPart (g a)).symm
  have hc_ne : (g a).content ≠ 0 := content_eq_zero_iff.not.mpr hg_ne
  have hR_prim : (g a).primPart.IsPrimitive := isPrimitive_primPart (g a)
  have hR_deg : (g a).primPart.natDegree = f.natDegree := by
    have h1 := congrArg natDegree hg_eq
    rw [natDegree_C_mul hc_ne] at h1
    omega
  have hR_irr : Irreducible (g a).primPart := by
    apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hR_prim).mpr
    let F : ℚ[X] := f.map (Int.castRingHom ℚ)
    have hF_irr : Irreducible F :=
      (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hf.isPrimitive (by omega))).mp hf
    have hMQ : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
    let : Invertible (M : ℚ) := invertibleOfNonzero hMQ
    let e := algEquivCMulXAddC (M : ℚ) (a.val : ℚ)
    have hmap_g : (g a).map (Int.castRingHom ℚ) = e F := by
      apply Polynomial.funext
      intro x
      change ((f.comp (C (a.val : ℤ) + C (M : ℤ) * X)).map (Int.castRingHom ℚ)).eval x =
        (F.comp (C (M : ℚ) * X + C (a.val : ℚ))).eval x
      simp only [F, eval_map, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval₂_comp,
        eval₂_add, eval₂_mul, eval₂_C, eval₂_X, Int.coe_castRingHom, Int.cast_natCast, add_comm]
    have hg_irr : Irreducible ((g a).map (Int.castRingHom ℚ)) := by
      rw [hmap_g]
      exact (MulEquiv.irreducible_iff e).mpr hF_irr
    have hmap_eq : C ((g a).content : ℚ) * (g a).primPart.map (Int.castRingHom ℚ) =
        (g a).map (Int.castRingHom ℚ) := by
      have h1 := congrArg (Polynomial.map (Int.castRingHom ℚ)) hg_eq
      simpa only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom] using h1
    have hunit : IsUnit (C ((g a).content : ℚ) : ℚ[X]) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by exact_mod_cast hc_ne))
    rw [← hmap_eq] at hg_irr
    exact (irreducible_isUnit_mul hunit).mp hg_irr
  refine ⟨hR_irr, by dsimp only; omega, ?_, ?_⟩
  · intro p hp
    exact OMAProof.Erdos976FixedPrime.no_fixed_prime_divisor hD hM rfl hAB a.val hp hR_deg
  · intro u
    have h1 := congrArg (fun P => P.eval (u : ℤ)) hg_eq
    simp only [eval_mul, eval_C] at h1
    rw [h1]
    dsimp only [g]
    rw [eval_comp]
    simp [Nat.cast_add, Nat.cast_mul]

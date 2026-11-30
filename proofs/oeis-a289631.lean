import OMAStatements.S_oeis_a289631

-- Problem: A289631: Prime powers P for which the number of modulo P residues among sums of two sixth powers is less than P.
-- Upstream: formal-conjectures statements/oeis-a289631.lean:0 (declaration OMA.S_oeis_a289631.main)
-- Credit: @i-kacba (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset OMA.S_oeis_a289631

section

section
variable (p : ℕ) [Fact p.Prime]

private lemma char_unit_norm (χ : MulChar (ZMod p) ℂ) (u : (ZMod p)ˣ) : ‖χ u‖ = 1 := by
  have hpow : ‖χ u‖ ^ Fintype.card (ZMod p)ˣ = 1 := by
    rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
      Units.val_one, map_one, norm_one]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (Fintype.card_ne_zero : Fintype.card (ZMod p)ˣ ≠ 0)).mp (by simp [hpow])

private lemma conjugate_jacobi (χ ψ : MulChar (ZMod p) ℂ) :
    jacobiSum χ⁻¹ ψ⁻¹ = star (jacobiSum χ ψ) := by
  simp only [jacobiSum, star_sum, star_mul, MulChar.star_apply', mul_comm]

private lemma jacobi_norm_le (χ ψ : MulChar (ZMod p) ℂ) (hn : χ ≠ 1 ∨ ψ ≠ 1) :
    ‖jacobiSum χ ψ‖ ≤ Real.sqrt p := by
  have hp : 1 ≤ Real.sqrt p := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    simpa using Real.sqrt_le_sqrt this
  by_cases hχ : χ = 1
  · subst χ
    have hψ : ψ ≠ 1 := hn.resolve_left (by simp)
    simpa [jacobiSum_one_nontrivial hψ] using hp
  by_cases hψ : ψ = 1
  · subst ψ
    rw [jacobiSum_comm, jacobiSum_one_nontrivial hχ]
    simpa using hp
  by_cases hprod : χ * ψ = 1
  · have heq : ψ = χ⁻¹ := eq_inv_of_mul_eq_one_right hprod
    subst ψ
    rw [jacobiSum_nontrivial_inv hχ, norm_neg]
    have hu : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hnorm : ‖χ (-1)‖ = 1 := char_unit_norm p χ (Units.mk0 (-1 : ZMod p) hu)
    exact hnorm.symm ▸ hp
  have hchar : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact (Fact.out : p.Prime).ne_zero.symm
  have h := congrArg norm (jacobiSum_mul_jacobiSum_inv hchar hχ hψ hprod)
  rw [conjugate_jacobi, norm_mul, norm_star, Complex.norm_natCast, ZMod.card] at h
  nlinarith [Real.sq_sqrt (show 0 ≤ (p : ℝ) by positivity), norm_nonneg (jacobiSum χ ψ),
    Real.sqrt_nonneg (p : ℝ)]

private lemma scaled_jacobi (χ ψ : MulChar (ZMod p) ℂ) (r : ZMod p) (hr : r ≠ 0) :
    (∑ x : ZMod p, χ x * ψ (r-x)) = χ r * ψ r * jacobiSum χ ψ := by
  calc
    _ = ∑ x : ZMod p, χ (r*x) * ψ (r-r*x) := by
      exact (Fintype.sum_equiv (Equiv.mulLeft₀ r hr)
        (fun x => χ (r*x) * ψ (r-r*x)) (fun x => χ x * ψ (r-x)) (fun _ => rfl)).symm
    _ = _ := by
      simp_rw [← mul_one_sub, map_mul]
      rw [jacobiSum, Finset.mul_sum]
      apply sum_congr rfl
      intro _ _
      ring

/-- Characters trivial on the subgroup of sixth powers of units. -/
private noncomputable def sixthPowerChars : Subgroup (MulChar (ZMod p) ℂ) :=
  (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod p) ℂ
    (powMonoidHom 6 : (ZMod p)ˣ →* (ZMod p)ˣ).range).ofDual

private lemma small_char_group : Nat.card (sixthPowerChars p) ≤ 6 := by
  rw [sixthPowerChars, MulChar.card_subgroupOrderIsoSubgroupMulChar]
  change (powMonoidHom 6 : (ZMod p)ˣ →* (ZMod p)ˣ).range.index ≤ 6
  rw [IsCyclic.index_powMonoidHom_range]
  exact Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)

private lemma char_sum_eq_zero (x : ZMod p) (hx : ¬ ∃ a : ZMod p, a^6 = x)
    [Fintype (sixthPowerChars p)] : ∑ χ : sixthPowerChars p, (χ.val : MulChar (ZMod p) ℂ) x = 0 := by
  by_cases h0 : x = 0
  · exact (hx ⟨0, by simp [h0]⟩).elim
  let u : (ZMod p)ˣ := Units.mk0 x h0
  have hu : u ∉ (powMonoidHom 6 : (ZMod p)ˣ →* (ZMod p)ˣ).range := by
    rintro ⟨a, ha⟩
    apply hx
    exact ⟨a.val, by simpa [u] using congrArg Units.val ha⟩
  have hex : ∃ χ : sixthPowerChars p, (χ.val : MulChar (ZMod p) ℂ) x ≠ 1 := by
    by_contra! hn
    apply hu
    let iso := MulChar.subgroupOrderIsoSubgroupMulChar (ZMod p) ℂ
    have hu' : u ∈ iso.symm (OrderDual.toDual (sixthPowerChars p)) := by
      apply MulChar.mem_subgroupOrderIsoSubgroupMulChar_symm_iff.mpr
      intro χ hχ
      exact hn ⟨χ,hχ⟩
    simpa [iso, sixthPowerChars] using hu'
  obtain ⟨χ, hχ⟩ := hex
  let S := ∑ ψ : sixthPowerChars p, (ψ.val : MulChar (ZMod p) ℂ) x
  have h : (χ.val : MulChar (ZMod p) ℂ) x * S = S := by
    dsimp only [S]
    rw [mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft χ) _ _ (fun _ => by simp)
  have hmul : ((χ.val : MulChar (ZMod p) ℂ) x - 1) * S = 0 := by
    rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hχ)

/-- The principal Jacobi sum dominates the at most 35 other terms. -/
private lemma sixth_powers_large (hp : 1300 ≤ p) (r : ZMod p) :
    ∃ x y : ZMod p, x^6 + y^6 = r := by
  classical
  by_cases hr : r = 0
  · subst r; exact ⟨0,0,by norm_num⟩
  by_contra! hmissing
  let K := sixthPowerChars p
  let : Fintype K := Fintype.ofFinite K
  let S (x : ZMod p) := ∑ χ : K, (χ.val : MulChar (ZMod p) ℂ) x
  have hvanish : (∑ x : ZMod p, S x * S (r-x)) = 0 := by
    apply sum_eq_zero
    intro x _
    by_cases hx : ∃ a : ZMod p, a^6 = x
    · obtain ⟨a,ha⟩ := hx
      have hb : ¬ ∃ b : ZMod p, b^6 = r-x := by
        rintro ⟨b,hb⟩
        exact hmissing a b (by rw [ha,hb]; ring)
      have hz : S (r-x) = 0 := char_sum_eq_zero p _ hb
      simp [hz]
    · have hz : S x = 0 := char_sum_eq_zero p _ hx
      simp [hz]
  let C (q : K × K) := (q.1.val : MulChar (ZMod p) ℂ) r * (q.2.val : MulChar (ZMod p) ℂ) r *
    jacobiSum q.1.val q.2.val
  have hsum : (∑ q : K × K, C q) = 0 := by
    rw [← hvanish, Fintype.sum_prod_type]
    simp only [C, ← scaled_jacobi p _ _ r hr, S, Finset.sum_mul, Finset.mul_sum]
    let f (χ ψ : K) (x : ZMod p) : ℂ := (χ.val : MulChar (ZMod p) ℂ) x * (ψ.val : MulChar (ZMod p) ℂ) (r-x)
    change (∑ χ : K, ∑ ψ : K, ∑ x : ZMod p, f χ ψ x) = ∑ x : ZMod p, ∑ ψ : K, ∑ χ : K, f χ ψ x
    calc
      _ = ∑ χ : K, ∑ x : ZMod p, ∑ ψ : K, f χ ψ x := by
        exact sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ x : ZMod p, ∑ χ : K, ∑ ψ : K, f χ ψ x := Finset.sum_comm
      _ = _ := sum_congr rfl (fun _ _ => Finset.sum_comm)
  let e : K × K := (1,1)
  have he : C e = (p : ℂ) - 2 := by
    simp [C, e, MulChar.one_apply, isUnit_iff_ne_zero, hr, jacobiSum_one_one, ZMod.card]
  have hrest : (∑ q ∈ (univ : Finset (K × K)).erase e, C q) = -((p : ℂ) - 2) := by
    have h := sum_erase_add (univ : Finset (K × K)) C (mem_univ e)
    rw [hsum, he] at h
    exact eq_neg_of_add_eq_zero_left h
  have hcard : Fintype.card K ≤ 6 := by
    rw [← Nat.card_eq_fintype_card]
    exact small_char_group p
  have hrest_card : ((univ : Finset (K × K)).erase e).card ≤ 35 := by
    rw [card_erase_of_mem (mem_univ e), card_univ, Fintype.card_prod]
    have h := Nat.mul_le_mul hcard hcard
    omega
  have ht : ∀ q ∈ (univ : Finset (K × K)).erase e, ‖C q‖ ≤ Real.sqrt p := by
    rintro ⟨χ,ψ⟩ hq
    have hne : (χ.val : MulChar (ZMod p) ℂ) ≠ 1 ∨ (ψ.val : MulChar (ZMod p) ℂ) ≠ 1 := by
      by_contra! h
      have h1 : χ = 1 := Subtype.ext h.1
      have h2 : ψ = 1 := Subtype.ext h.2
      exact (mem_erase.mp hq).1 (by simp [e,h1,h2])
    have heq (χ : K) : ‖(χ.val : MulChar (ZMod p) ℂ) r‖ = 1 := by
      simpa using char_unit_norm p χ.val (Units.mk0 r hr)
    simpa [C, norm_mul, heq] using jacobi_norm_le p χ.val ψ.val hne
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
  have hn : (p : ℝ) - 2 ≤ 35 * Real.sqrt p := calc
    (p : ℝ) - 2 = ‖∑ q ∈ (univ : Finset (K × K)).erase e, C q‖ := by
      rw [hrest, norm_neg]
      change _ = ‖((p : ℝ) : ℂ) - ((2 : ℝ) : ℂ)‖
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    _ ≤ ∑ q ∈ (univ : Finset (K × K)).erase e, ‖C q‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ (univ : Finset (K × K)).erase e, Real.sqrt p := sum_le_sum ht
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrest_card) (Real.sqrt_nonneg _)
  have hc : (1300 : ℝ) ≤ p := by exact_mod_cast hp
  have hs := Real.sq_sqrt (show 0 ≤ (p : ℝ) by positivity)
  have hl : 36 ≤ Real.sqrt p := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 36)]
    exact Real.sqrt_le_sqrt (by linarith)
  nlinarith [mul_nonneg (show 0 ≤ Real.sqrt p - 36 by linarith)
    (show 0 ≤ Real.sqrt p + 1 by linarith)]

end

private abbrev Covers (m : ℕ) : Prop := ∀ r : ZMod m, ∃ a b : ZMod m, a^6+b^6 = r

private lemma cover_iff_not_lt (m : ℕ) [NeZero m] : Covers m ↔ ¬ res m < m := by
  classical
  let S := ((range m ×ˢ range m).image fun q => (q.1^6 + q.2^6) % m)
  have hsub : S ⊆ range m := by
    intro r hr
    obtain ⟨q, _, rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.mod_lt _ (NeZero.pos _))
  have hcov : Covers m ↔ S = range m := by
    constructor
    · intro h
      refine subset_antisymm hsub ?_
      intro r hr
      obtain ⟨a,b,hab⟩ := h (r : ZMod m)
      refine mem_image.mpr ⟨(a.val,b.val), mem_product.mpr
        ⟨mem_range.mpr (ZMod.val_lt a), mem_range.mpr (ZMod.val_lt b)⟩, ?_⟩
      have hc : (((a.val^6 + b.val^6 : ℕ)) : ZMod m) = (r : ZMod m) := by
        simpa using hab
      have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
      exact (show (a.val^6 + b.val^6) % m = r%m from hm).trans
        (Nat.mod_eq_of_lt (mem_range.mp hr))
    · intro h r
      have hm : r.val ∈ S := h ▸ mem_range.mpr (ZMod.val_lt r)
      obtain ⟨⟨a,b⟩, _, hval⟩ := mem_image.mp hm
      refine ⟨a,b,?_⟩
      suffices h : (((a^6+b^6 : ℕ)) : ZMod m) = (r.val : ZMod m) by simpa using h
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        (hval.trans (Nat.mod_eq_of_lt (ZMod.val_lt r)).symm)
  rw [hcov]
  constructor
  · intro h
    change ¬ S.card < m
    simp [h]
  · intro h
    apply Finset.eq_of_subset_of_card_le hsub
    simpa [res, S, Nat.not_lt] using h

private lemma cover_of_square {p : ℕ} [NeZero p] (hc : Covers (p^2)) : Covers p := by
  have hd : p ∣ p^2 := ⟨p, by ring⟩
  let q : ZMod (p^2) →+* ZMod p := ZMod.castHom hd _
  intro r
  obtain ⟨a,b,hab⟩ := hc (r.val : ZMod (p^2))
  refine ⟨q a,q b,?_⟩
  simpa using congrArg q hab

/-- Lift a representation using the nonzero derivative of the first sixth power. -/
private lemma nonzero_lift {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (a b r : ℕ) (ha : (a : ZMod p) ≠ 0)
    (h : (a : ZMod p)^6+(b : ZMod p)^6 = (r : ZMod p)) :
    ∃ x y : ZMod (p^2), x^6 + y^6 = (r : ZMod (p^2)) := by
  have h6 : (6 : ZMod p) ≠ 0 := by
    intro he
    have hd : p ∣ 6 := Int.natCast_dvd_natCast.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (6 : ℤ) p).mp (by simpa using he))
    rcases (Fact.out : p.Prime).dvd_mul.mp (show p ∣ 2*3 from hd) with hd | hd
    · exact (not_le_of_gt (show 2 < p by omega)) (Nat.le_of_dvd (by omega) hd)
    · exact (not_le_of_gt hp) (Nat.le_of_dvd (by omega) hd)
  have hmod : a^6+b^6 ≡ r [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa using h
  obtain ⟨d, hd⟩ := hmod.dvd
  push_cast at hd
  let t : ZMod p := (d : ZMod p) / (6 * (a : ZMod p)^5)
  have ht : (6 : ZMod p) * (a : ZMod p)^5 * (t.val : ZMod p) = (d : ZMod p) := by
    rw [ZMod.natCast_zmod_val, mul_comm, div_mul_cancel₀ _ (mul_ne_zero h6 (pow_ne_zero _ ha))]
  have ht' : ((6 * (a : ℤ)^5 * (t.val : ℤ) - d : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [ht, sub_self]
  obtain ⟨e,he⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ht'
  refine ⟨((a+p*t.val : ℕ) : ZMod (p^2)), (b : ZMod (p^2)), ?_⟩
  suffices hr : ((a+p*t.val)^6+b^6 : ℕ) ≡ r [MOD p^2] by
    simpa only [Nat.cast_add, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr
  apply Nat.modEq_iff_dvd.mpr
  push_cast
  let u := (a : ℤ)
  let v := (p : ℤ)
  let w := (t.val : ℤ)
  refine ⟨-(e + w^2*(15*u^4+20*u^3*v*w+15*u^2*v^2*w^2+6*u*v^3*w^3+v^4*w^4)), ?_⟩
  dsimp only [u,v,w]
  linear_combination hd - (p : ℤ) * he

private lemma cover_square_of_prime_cover {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 1) (hc : Covers p) : Covers (p^2) := by
  have hp3 : 3 < p := by
    have h := (Fact.out : p.Prime).two_le
    omega
  let : NeZero (p^2) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  intro r
  have hnonzero : ∃ a b : ZMod p, a ≠ 0 ∧ a^6+b^6 = (r.val : ZMod p) := by
    by_cases hr : (r.val : ZMod p) = 0
    · obtain ⟨i, hi⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
      have hi2 : i^2 = -1 := by simpa [pow_two] using hi.symm
      refine ⟨1,i,one_ne_zero,?_⟩
      calc
        _ = 1 + (i^2)^3 := by ring
        _ = _ := by rw [hi2,hr]; norm_num
    · obtain ⟨a,b,hab⟩ := hc (r.val : ZMod p)
      by_cases ha : a = 0
      · refine ⟨b,a,?_, by rwa [add_comm]⟩
        intro hb
        apply hr
        simpa [ha,hb] using hab.symm
      · exact ⟨a,b,ha,hab⟩
  obtain ⟨a,b,ha,hab⟩ := hnonzero
  have ha' : (a.val : ZMod p) ≠ 0 := by simpa using ha
  obtain ⟨x,y,h⟩ := nonzero_lift hp3 a.val b.val r.val ha' (by simpa using hab)
  exact ⟨x,y,by simpa using h⟩

private lemma sixth_zero {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (a b : ZMod p) (h : a^6+b^6 = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hn
    have hs : IsSquare (-1 : ZMod p) := by
      refine ⟨a^3/b^3, ?_⟩
      rw [← pow_two]
      have he : a^6 = -b^6 := eq_neg_of_add_eq_zero_left h
      rw [div_pow, ← pow_mul, ← pow_mul]
      norm_num at *
      rw [he, neg_div, div_self (pow_ne_zero _ hn)]
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hs) hp
  exact ⟨by simpa [hb] using h, hb⟩

private lemma missing_square_of_mod_three {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    ¬ Covers (p^2) := by
  let : NeZero (p^2) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  intro hc
  obtain ⟨x,y,hxy⟩ := hc (p : ZMod (p^2))
  have hnat : x.val^6+y.val^6 ≡ p [MOD p^2] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa using hxy
  have hd : p ∣ p^2 := ⟨p, by ring⟩
  have hz : (x.val : ZMod p)^6 + (y.val : ZMod p)^6 = 0 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hnat.of_dvd hd)
  obtain ⟨h₁,h₂⟩ := sixth_zero hp _ _ hz
  have dv₁ : p ∣ x.val := Nat.dvd_of_mod_eq_zero (by simpa only [ZMod.val_natCast, ZMod.val_zero] using congrArg ZMod.val h₁)
  have dv₂ : p ∣ y.val := Nat.dvd_of_mod_eq_zero (by simpa only [ZMod.val_natCast, ZMod.val_zero] using congrArg ZMod.val h₂)
  have hds : p^2 ∣ x.val^6 + y.val^6 := by
    exact dvd_add ((pow_dvd_pow p (by decide : 2 ≤ 6)).trans (pow_dvd_pow_of_dvd dv₁ _))
      ((pow_dvd_pow p (by decide : 2 ≤ 6)).trans (pow_dvd_pow_of_dvd dv₂ _))
  have hp_lt : p < p^2 := by
    have h := (Fact.out : p.Prime).two_le
    nlinarith
  have hbad : p % p^2 = 0 := hnat.symm.trans (show _ ≡ 0 [MOD p ^ 2] from by simpa [Nat.ModEq] using Nat.mod_eq_zero_of_dvd hds)
  rw [Nat.mod_eq_of_lt hp_lt] at hbad
  exact (Fact.out : p.Prime).ne_zero hbad

private def exception (p : ℕ) : Bool :=
  [13, 37, 61, 73, 109].contains p

private def needed (p : ℕ) : Bool :=
  decide (223 < p) || (p % 4 == 1 && !exception p)

private abbrev Row := ℕ × ℕ × List (ℕ × ℕ)

/-- A primitive root for each required prime below 1300, with a pair for each of its first six powers. -/
private def table : List Row := [
  (5, 2, [(0, 1), (1, 1), (0, 2), (2, 2), (0, 1), (1, 1)]),
  (17, 3, [(0, 1), (1, 5), (0, 7), (1, 7), (0, 2), (1, 8)]),
  (29, 2, [(0, 1), (1, 1), (0, 3), (1, 4), (0, 9), (3, 12)]),
  (41, 6, [(0, 1), (1, 15), (0, 12), (1, 10), (0, 20), (2, 5)]),
  (53, 2, [(0, 1), (1, 1), (0, 18), (1, 19), (0, 6), (4, 12)]),
  (89, 3, [(0, 1), (1, 4), (0, 29), (3, 43), (0, 40), (1, 2)]),
  (97, 5, [(0, 1), (9, 10), (9, 18), (1, 10), (26, 26), (4, 6)]),
  (101, 2, [(0, 1), (1, 1), (0, 26), (2, 40), (0, 31), (1, 22)]),
  (113, 3, [(0, 1), (1, 9), (0, 33), (1, 19), (0, 41), (1, 7)]),
  (137, 3, [(0, 1), (1, 57), (0, 29), (2, 41), (0, 19), (1, 66)]),
  (149, 2, [(0, 1), (1, 1), (0, 70), (1, 74), (0, 17), (1, 46)]),
  (157, 5, [(0, 1), (1, 21), (2, 15), (4, 8), (1, 9), (1, 32)]),
  (173, 2, [(0, 1), (1, 1), (0, 12), (2, 4), (0, 29), (1, 62)]),
  (181, 2, [(0, 1), (1, 1), (3, 7), (2, 27), (2, 17), (3, 12)]),
  (193, 5, [(0, 1), (11, 28), (1, 17), (1, 22), (4, 56), (2, 24)]),
  (197, 2, [(0, 1), (1, 1), (0, 21), (1, 38), (0, 47), (6, 71)]),
  (227, 2, [(0, 1), (1, 1), (0, 86), (1, 68), (0, 95), (2, 72)]),
  (229, 6, [(0, 1), (11, 16), (5, 31), (7, 57), (8, 31), (1, 16)]),
  (233, 3, [(0, 1), (1, 32), (0, 35), (1, 20), (0, 60), (1, 35)]),
  (239, 7, [(0, 1), (1, 23), (0, 30), (2, 52), (0, 56), (4, 38)]),
  (241, 7, [(0, 1), (1, 3), (1, 26), (6, 28), (4, 38), (1, 8)]),
  (251, 6, [(0, 1), (1, 100), (0, 26), (2, 53), (0, 77), (1, 15)]),
  (257, 3, [(0, 1), (1, 121), (0, 110), (1, 75), (0, 21), (1, 22)]),
  (263, 5, [(0, 1), (1, 126), (0, 95), (1, 98), (0, 83), (4, 116)]),
  (269, 2, [(0, 1), (1, 1), (0, 85), (2, 89), (0, 38), (5, 102)]),
  (271, 6, [(0, 1), (3, 31), (1, 7), (4, 42), (2, 16), (1, 3)]),
  (277, 5, [(0, 1), (1, 56), (4, 13), (7, 7), (9, 51), (15, 46)]),
  (281, 3, [(0, 1), (1, 20), (0, 15), (3, 14), (0, 56), (1, 88)]),
  (283, 3, [(0, 1), (4, 18), (4, 15), (5, 9), (4, 60), (11, 79)]),
  (293, 2, [(0, 1), (1, 1), (0, 45), (2, 78), (0, 26), (1, 105)]),
  (307, 5, [(0, 1), (1, 15), (1, 9), (9, 10), (6, 39), (1, 14)]),
  (311, 17, [(0, 1), (1, 152), (0, 19), (3, 62), (0, 50), (1, 62)]),
  (313, 10, [(0, 1), (5, 23), (2, 13), (12, 59), (6, 10), (1, 84)]),
  (317, 2, [(0, 1), (1, 1), (0, 56), (1, 71), (0, 34), (1, 104)]),
  (331, 3, [(0, 1), (2, 80), (4, 67), (7, 49), (1, 89), (6, 60)]),
  (337, 10, [(0, 1), (4, 8), (2, 7), (7, 51), (1, 40), (8, 51)]),
  (347, 2, [(0, 1), (1, 1), (0, 149), (5, 146), (0, 7), (1, 165)]),
  (349, 2, [(0, 1), (1, 1), (2, 12), (4, 33), (2, 70), (1, 3)]),
  (353, 3, [(0, 1), (1, 113), (0, 114), (3, 61), (0, 65), (1, 130)]),
  (359, 7, [(0, 1), (1, 42), (0, 41), (4, 36), (0, 114), (1, 33)]),
  (367, 6, [(0, 1), (7, 14), (16, 77), (7, 36), (3, 23), (3, 54)]),
  (373, 2, [(0, 1), (1, 1), (6, 87), (1, 43), (8, 40), (1, 6)]),
  (379, 2, [(0, 1), (1, 1), (3, 71), (3, 34), (2, 114), (13, 100)]),
  (383, 5, [(0, 1), (1, 143), (0, 188), (1, 82), (0, 108), (3, 30)]),
  (389, 2, [(0, 1), (1, 1), (0, 51), (1, 68), (0, 122), (3, 65)]),
  (397, 5, [(0, 1), (1, 53), (8, 15), (1, 8), (9, 33), (21, 76)]),
  (401, 3, [(0, 1), (1, 163), (0, 97), (3, 175), (0, 186), (1, 71)]),
  (409, 21, [(0, 1), (20, 89), (3, 26), (1, 96), (4, 13), (7, 40)]),
  (419, 2, [(0, 1), (1, 1), (0, 198), (1, 204), (0, 182), (2, 153)]),
  (421, 2, [(0, 1), (1, 1), (2, 91), (1, 37), (2, 47), (23, 47)]),
  (431, 7, [(0, 1), (1, 143), (0, 137), (1, 164), (0, 195), (4, 42)]),
  (433, 5, [(0, 1), (1, 33), (6, 84), (4, 95), (2, 40), (11, 75)]),
  (439, 15, [(0, 1), (1, 124), (1, 81), (14, 50), (6, 73), (1, 119)]),
  (443, 2, [(0, 1), (1, 1), (0, 11), (3, 180), (0, 121), (2, 212)]),
  (449, 3, [(0, 1), (1, 117), (0, 42), (3, 167), (0, 32), (1, 104)]),
  (457, 13, [(0, 1), (11, 49), (1, 84), (12, 125), (6, 54), (47, 80)]),
  (461, 2, [(0, 1), (1, 1), (0, 35), (2, 198), (0, 158), (3, 160)]),
  (463, 3, [(0, 1), (5, 140), (1, 96), (5, 71), (7, 13), (1, 75)]),
  (467, 2, [(0, 1), (1, 1), (0, 86), (1, 103), (0, 76), (2, 95)]),
  (479, 13, [(0, 1), (1, 118), (0, 194), (1, 17), (0, 205), (2, 94)]),
  (487, 3, [(0, 1), (10, 27), (1, 91), (2, 36), (9, 38), (1, 3)]),
  (491, 2, [(0, 1), (1, 1), (0, 107), (4, 86), (0, 156), (1, 57)]),
  (499, 7, [(0, 1), (1, 9), (4, 69), (2, 102), (5, 6), (3, 113)]),
  (503, 5, [(0, 1), (1, 141), (0, 121), (2, 135), (0, 54), (2, 97)]),
  (509, 2, [(0, 1), (1, 1), (0, 143), (2, 24), (0, 89), (7, 13)]),
  (521, 3, [(0, 1), (1, 15), (0, 195), (1, 113), (0, 8), (1, 85)]),
  (523, 2, [(0, 1), (1, 1), (10, 40), (5, 9), (5, 101), (12, 98)]),
  (541, 2, [(0, 1), (1, 1), (10, 17), (1, 13), (1, 34), (4, 98)]),
  (547, 2, [(0, 1), (1, 1), (9, 50), (21, 29), (7, 30), (11, 64)]),
  (557, 2, [(0, 1), (1, 1), (0, 92), (1, 34), (0, 109), (7, 218)]),
  (563, 2, [(0, 1), (1, 1), (0, 245), (1, 99), (0, 216), (2, 237)]),
  (569, 3, [(0, 1), (1, 53), (0, 97), (1, 214), (0, 264), (1, 52)]),
  (571, 3, [(0, 1), (9, 102), (4, 90), (5, 164), (41, 86), (2, 10)]),
  (577, 5, [(0, 1), (2, 7), (1, 9), (3, 150), (4, 107), (3, 52)]),
  (587, 2, [(0, 1), (1, 1), (0, 30), (1, 164), (0, 274), (1, 139)]),
  (593, 3, [(0, 1), (1, 68), (0, 195), (2, 60), (0, 73), (1, 125)]),
  (599, 7, [(0, 1), (1, 189), (0, 124), (1, 280), (0, 198), (1, 192)]),
  (601, 7, [(0, 1), (5, 81), (9, 40), (4, 7), (1, 131), (4, 28)]),
  (607, 3, [(0, 1), (10, 125), (1, 71), (1, 82), (12, 37), (1, 99)]),
  (613, 2, [(0, 1), (1, 1), (1, 173), (21, 26), (3, 127), (3, 44)]),
  (617, 3, [(0, 1), (1, 144), (0, 227), (2, 75), (0, 299), (1, 170)]),
  (619, 2, [(0, 1), (1, 1), (2, 74), (13, 34), (13, 62), (1, 18)]),
  (631, 3, [(0, 1), (5, 137), (1, 94), (5, 136), (8, 97), (1, 79)]),
  (641, 3, [(0, 1), (1, 61), (0, 165), (1, 189), (0, 303), (1, 46)]),
  (643, 11, [(0, 1), (1, 93), (5, 23), (25, 88), (4, 111), (3, 143)]),
  (647, 5, [(0, 1), (1, 298), (0, 213), (1, 27), (0, 79), (1, 77)]),
  (653, 2, [(0, 1), (1, 1), (0, 125), (1, 316), (0, 47), (1, 208)]),
  (659, 2, [(0, 1), (1, 1), (0, 282), (7, 27), (0, 215), (2, 33)]),
  (661, 2, [(0, 1), (1, 1), (1, 137), (2, 24), (5, 65), (1, 148)]),
  (673, 5, [(0, 1), (4, 81), (6, 101), (11, 43), (1, 72), (3, 120)]),
  (677, 2, [(0, 1), (1, 1), (0, 234), (2, 140), (0, 81), (5, 65)]),
  (683, 5, [(0, 1), (1, 16), (0, 334), (2, 268), (0, 227), (2, 258)]),
  (691, 3, [(0, 1), (5, 20), (8, 154), (6, 6), (1, 26), (2, 7)]),
  (701, 2, [(0, 1), (1, 1), (0, 285), (1, 214), (0, 91), (1, 347)]),
  (709, 2, [(0, 1), (1, 1), (11, 23), (3, 20), (19, 79), (3, 195)]),
  (719, 11, [(0, 1), (1, 3), (0, 92), (2, 284), (0, 164), (2, 70)]),
  (727, 5, [(0, 1), (1, 9), (3, 30), (3, 107), (7, 30), (10, 136)]),
  (733, 6, [(0, 1), (2, 23), (3, 63), (3, 53), (8, 218), (10, 52)]),
  (739, 3, [(0, 1), (2, 158), (5, 128), (1, 110), (1, 91), (17, 114)]),
  (743, 5, [(0, 1), (1, 114), (0, 269), (1, 182), (0, 290), (1, 26)]),
  (751, 3, [(0, 1), (11, 121), (1, 12), (1, 90), (1, 80), (2, 86)]),
  (757, 2, [(0, 1), (1, 1), (1, 10), (8, 52), (20, 92), (5, 65)]),
  (761, 6, [(0, 1), (1, 298), (0, 22), (2, 125), (0, 277), (1, 143)]),
  (769, 11, [(0, 1), (8, 110), (2, 223), (4, 144), (5, 11), (5, 121)]),
  (773, 2, [(0, 1), (1, 1), (0, 352), (2, 199), (0, 224), (5, 190)]),
  (787, 2, [(0, 1), (1, 1), (4, 66), (10, 128), (4, 53), (1, 113)]),
  (797, 2, [(0, 1), (1, 1), (0, 230), (2, 131), (0, 298), (3, 110)]),
  (809, 3, [(0, 1), (1, 110), (0, 60), (1, 93), (0, 364), (1, 246)]),
  (811, 3, [(0, 1), (4, 65), (4, 79), (4, 64), (8, 114), (9, 95)]),
  (821, 2, [(0, 1), (1, 1), (0, 240), (1, 12), (0, 130), (4, 330)]),
  (823, 3, [(0, 1), (2, 158), (1, 36), (1, 129), (6, 191), (3, 143)]),
  (827, 2, [(0, 1), (1, 1), (0, 340), (3, 207), (0, 180), (1, 146)]),
  (829, 2, [(0, 1), (1, 1), (25, 107), (2, 96), (1, 56), (3, 84)]),
  (839, 11, [(0, 1), (1, 243), (0, 50), (1, 232), (0, 17), (3, 155)]),
  (853, 2, [(0, 1), (1, 1), (1, 52), (2, 75), (4, 230), (15, 261)]),
  (857, 3, [(0, 1), (1, 118), (0, 19), (1, 398), (0, 361), (1, 110)]),
  (859, 2, [(0, 1), (1, 1), (2, 25), (8, 203), (2, 137), (4, 81)]),
  (863, 5, [(0, 1), (1, 12), (0, 271), (1, 289), (0, 86), (2, 267)]),
  (877, 2, [(0, 1), (1, 1), (5, 100), (6, 54), (2, 73), (8, 145)]),
  (881, 3, [(0, 1), (1, 191), (0, 151), (1, 165), (0, 105), (1, 335)]),
  (883, 2, [(0, 1), (1, 1), (9, 90), (4, 112), (8, 114), (1, 74)]),
  (887, 5, [(0, 1), (1, 242), (0, 271), (7, 346), (0, 180), (1, 245)]),
  (907, 2, [(0, 1), (1, 1), (13, 122), (10, 93), (1, 57), (3, 185)]),
  (911, 17, [(0, 1), (1, 254), (0, 309), (1, 200), (0, 174), (1, 136)]),
  (919, 7, [(0, 1), (6, 131), (7, 163), (42, 237), (21, 22), (8, 128)]),
  (929, 3, [(0, 1), (1, 401), (0, 109), (2, 296), (0, 196), (1, 299)]),
  (937, 5, [(0, 1), (8, 10), (4, 72), (1, 47), (5, 53), (7, 159)]),
  (941, 2, [(0, 1), (1, 1), (0, 260), (2, 257), (0, 152), (6, 316)]),
  (947, 2, [(0, 1), (1, 1), (0, 303), (3, 73), (0, 50), (1, 129)]),
  (953, 3, [(0, 1), (1, 295), (0, 152), (1, 254), (0, 232), (1, 372)]),
  (967, 5, [(0, 1), (7, 114), (11, 44), (9, 207), (1, 112), (3, 160)]),
  (971, 6, [(0, 1), (1, 244), (0, 18), (4, 293), (0, 324), (1, 79)]),
  (977, 3, [(0, 1), (1, 33), (0, 151), (3, 273), (0, 330), (1, 393)]),
  (983, 5, [(0, 1), (1, 17), (0, 130), (1, 149), (0, 189), (1, 467)]),
  (991, 6, [(0, 1), (4, 117), (14, 50), (1, 162), (1, 62), (1, 25)]),
  (997, 7, [(0, 1), (7, 114), (1, 50), (2, 47), (3, 156), (4, 37)]),
  (1009, 11, [(0, 1), (11, 109), (17, 74), (7, 47), (9, 184), (6, 14)]),
  (1013, 3, [(0, 1), (3, 403), (0, 37), (3, 416), (0, 356), (3, 424)]),
  (1019, 2, [(0, 1), (1, 1), (0, 234), (5, 447), (0, 270), (1, 69)]),
  (1021, 10, [(0, 1), (1, 251), (2, 90), (2, 92), (31, 204), (3, 7)]),
  (1031, 14, [(0, 1), (1, 367), (0, 261), (1, 95), (0, 75), (3, 191)]),
  (1033, 5, [(0, 1), (6, 187), (4, 203), (2, 203), (4, 72), (2, 19)]),
  (1039, 3, [(0, 1), (2, 42), (1, 115), (1, 28), (9, 270), (1, 7)]),
  (1049, 3, [(0, 1), (1, 265), (0, 332), (1, 168), (0, 79), (1, 110)]),
  (1051, 7, [(0, 1), (7, 142), (2, 37), (1, 56), (6, 15), (4, 92)]),
  (1061, 2, [(0, 1), (1, 1), (0, 111), (1, 321), (0, 411), (1, 73)]),
  (1063, 3, [(0, 1), (4, 154), (1, 122), (21, 119), (2, 12), (1, 147)]),
  (1069, 6, [(0, 1), (22, 204), (22, 170), (6, 129), (2, 140), (4, 51)]),
  (1087, 3, [(0, 1), (3, 183), (1, 33), (2, 32), (2, 129), (8, 201)]),
  (1091, 2, [(0, 1), (1, 1), (0, 462), (1, 120), (0, 392), (1, 418)]),
  (1093, 5, [(0, 1), (1, 206), (3, 199), (1, 192), (4, 11), (3, 219)]),
  (1097, 3, [(0, 1), (1, 68), (0, 13), (3, 490), (0, 169), (1, 420)]),
  (1103, 5, [(0, 1), (1, 79), (0, 223), (2, 491), (0, 94), (1, 276)]),
  (1109, 2, [(0, 1), (1, 1), (0, 482), (2, 222), (0, 543), (3, 207)]),
  (1117, 2, [(0, 1), (1, 1), (1, 30), (8, 246), (3, 160), (4, 160)]),
  (1123, 2, [(0, 1), (1, 1), (10, 74), (1, 49), (2, 154), (6, 29)]),
  (1129, 11, [(0, 1), (26, 133), (7, 104), (4, 141), (8, 68), (2, 118)]),
  (1151, 17, [(0, 1), (1, 296), (0, 367), (1, 279), (0, 22), (5, 494)]),
  (1153, 5, [(0, 1), (3, 20), (7, 251), (4, 96), (3, 57), (11, 166)]),
  (1163, 5, [(0, 1), (1, 63), (0, 513), (2, 336), (0, 331), (4, 523)]),
  (1171, 2, [(0, 1), (1, 1), (11, 20), (15, 45), (2, 76), (6, 216)]),
  (1181, 7, [(0, 1), (1, 104), (0, 388), (1, 72), (0, 557), (1, 5)]),
  (1187, 2, [(0, 1), (1, 1), (0, 46), (3, 279), (0, 258), (2, 556)]),
  (1193, 3, [(0, 1), (1, 270), (0, 150), (1, 145), (0, 167), (1, 82)]),
  (1201, 11, [(0, 1), (1, 176), (1, 321), (1, 47), (1, 214), (5, 95)]),
  (1213, 2, [(0, 1), (1, 1), (3, 10), (6, 74), (7, 288), (5, 154)]),
  (1217, 3, [(0, 1), (1, 60), (0, 23), (2, 292), (0, 529), (1, 293)]),
  (1223, 5, [(0, 1), (1, 333), (0, 368), (2, 402), (0, 329), (2, 131)]),
  (1229, 2, [(0, 1), (1, 1), (0, 272), (1, 478), (0, 244), (1, 334)]),
  (1231, 3, [(0, 1), (6, 209), (1, 148), (5, 345), (1, 201), (3, 268)]),
  (1237, 2, [(0, 1), (1, 1), (8, 64), (10, 319), (3, 85), (5, 171)]),
  (1249, 7, [(0, 1), (9, 131), (3, 368), (5, 288), (1, 46), (1, 368)]),
  (1259, 2, [(0, 1), (1, 1), (0, 106), (1, 568), (0, 95), (2, 88)]),
  (1277, 2, [(0, 1), (1, 1), (0, 422), (2, 628), (0, 581), (4, 601)]),
  (1279, 3, [(0, 1), (26, 85), (1, 229), (8, 34), (4, 10), (3, 55)]),
  (1283, 2, [(0, 1), (1, 1), (0, 228), (3, 214), (0, 619), (1, 560)]),
  (1289, 6, [(0, 1), (1, 379), (0, 472), (2, 417), (0, 213), (1, 78)]),
  (1291, 2, [(0, 1), (1, 1), (6, 304), (4, 55), (2, 221), (13, 77)]),
  (1297, 10, [(0, 1), (6, 335), (2, 61), (3, 116), (2, 278), (2, 158)])
]

private def checkRoot (p g : ℕ) : Bool :=
  decide (0 < g ∧ g < p) && (p-1).primeFactorsList.all fun q =>
    g^((p-1)/q) % p != 1

private def checkReps (p g : ℕ) (pairs : List (ℕ × ℕ)) : Bool :=
  (List.range 6).all fun j =>
    let (a,b) := pairs.getD j (0,0)
    (a^6 + b^6) % p == g^j % p

set_option maxRecDepth 12000 in
private theorem checked_primes :
    ((List.range 1300).filter fun p => needed p && decide (2 ≤ p ∧ p.minFac = p)) =
      table.map Prod.fst := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem checked_rows :
    table.all (fun (p,g,pairs) => checkRoot p g && checkReps p g pairs) = true := by
  decide +kernel

private theorem table_sound {p : ℕ} (h₁ : needed p = true) (h₂ : p < 1300) (hp : p.Prime) :
    ∃ g : ℕ, (0 < g ∧ g < p) ∧
      (∀ q ∈ (p-1).primeFactorsList, g^((p-1)/q) % p ≠ 1) ∧
      ∀ j < 6, ∃ a b : ℕ, a^6 + b^6 ≡ g^j [MOD p] := by
  have hl : p ∈ (List.range 1300).filter (fun p => needed p && decide (2 ≤ p ∧ p.minFac = p)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr h₂, by simp [h₁, Nat.prime_def_minFac.mp hp]⟩
  rw [checked_primes] at hl
  obtain ⟨⟨q,g,pairs⟩, hrow, hq⟩ := List.mem_map.mp hl
  change q = p at hq
  subst q
  have h := List.all_eq_true.mp checked_rows (p,g,pairs) hrow
  simp only [Bool.and_eq_true] at h
  obtain ⟨hroot,hrep⟩ := h
  simp only [checkRoot, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hroot
  refine ⟨g,hroot.1,?_ ,?_⟩
  · intro q hq
    simpa [bne_iff_ne] using hroot.2 q hq
  · intro j hj
    have hval := List.all_eq_true.mp hrep j (List.mem_range.mpr hj)
    refine ⟨(pairs.getD j (0,0)).1, (pairs.getD j (0,0)).2, ?_⟩
    simpa [checkReps, Nat.ModEq] using hval

private theorem sixth_powers_small {p : ℕ} [Fact p.Prime] (h₁ : needed p = true) (h₂ : p < 1300)
    (r : ZMod p) : ∃ a b : ZMod p, a^6 + b^6 = r := by
  by_cases hr : r = 0
  · subst r; exact ⟨0,0,by norm_num⟩
  obtain ⟨g, hg, hroot, hrep⟩ := table_sound h₁ h₂ Fact.out
  have hp := (Fact.out : p.Prime).one_lt
  have hg₀ : (g : ZMod p) ≠ 0 := by
    intro heq
    have hv := congrArg ZMod.val heq
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hg.2] at hv
    omega
  let gg := Units.mk0 (g : ZMod p) hg₀
  have hcard : Nat.card (ZMod p)ˣ = p-1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  have horder : orderOf gg = p-1 := by
    have hd := orderOf_dvd_natCard gg
    rw [hcard] at hd
    have hle := Nat.le_of_dvd (by omega : 0 < p-1) hd
    by_contra! hn
    obtain ⟨k,hk⟩ := hd
    have hkgt : 1 < k := by
      by_contra! h
      interval_cases k <;> simp_all
    obtain ⟨q,hq,⟨l,hl⟩⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hmul : p-1 = q * (orderOf gg * l) := by
      rw [hk,hl]
      ac_rfl
    have hquot : (p-1)/q = orderOf gg * l := by
      rw [hmul, Nat.mul_div_cancel_left _ hq.pos]
    have hmem : q ∈ (p-1).primeFactorsList :=
      (Nat.mem_primeFactorsList (by omega)).mpr ⟨hq, ⟨_,hmul⟩⟩
    apply hroot q hmem
    have hpow : gg ^ ((p-1)/q) = 1 := by
      rw [hquot, pow_mul, pow_orderOf_eq_one, one_pow]
    have hmod : g ^ ((p-1)/q) ≡ 1 [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa [gg] using congrArg Units.val hpow
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < p by omega)] using hmod
  -- Scaling by a sixth power extends the six representatives to the whole field.
  have hgen : Subgroup.zpowers gg = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, horder, hcard]
  have hmem : Units.mk0 r hr ∈ Subgroup.zpowers gg := by simp [hgen]
  obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hmem)
  have hk' : (g : ZMod p)^k = r := by
    simpa [gg] using congrArg Units.val hk
  obtain ⟨a,b,habc⟩ := hrep (k%6) (Nat.mod_lt _ (by decide))
  have habc' : (a : ZMod p)^6 + (b : ZMod p)^6 = (g : ZMod p)^(k%6) := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr habc
  let t : ZMod p := (g : ZMod p)^(k/6)
  refine ⟨(a : ZMod p)*t, (b : ZMod p)*t, ?_⟩
  calc
    _ = ((a : ZMod p)^6 + (b : ZMod p)^6) * t^6 := by ring
    _ = r := by
      rw [habc', show t ^ 6 = (g : ZMod p)^(6 * (k/6)) by simp [t, ← pow_mul, Nat.mul_comm],
        ← pow_add, Nat.mod_add_div, hk']

private lemma missing_at_exception {p : ℕ}
    (hp : p ∈ ({13, 37, 61, 73, 109} : Finset ℕ)) : ¬ Covers p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · intro h
    exact (by decide +kernel : ¬ ∃ a b : ZMod 13, a^6+b^6 = 3) (h 3)
  · intro h
    exact (by decide +kernel : ¬ ∃ a b : ZMod 37, a^6+b^6 = 3) (h 3)
  · intro h
    exact (by decide +kernel : ¬ ∃ a b : ZMod 61, a^6+b^6 = 5) (h 5)
  · intro h
    exact (by decide +kernel : ¬ ∃ a b : ZMod 73, a^6+b^6 = 13) (h 13)
  · intro h
    exact (by decide +kernel : ¬ ∃ a b : ZMod 109, a^6+b^6 = 6) (h 6)

private lemma covers_of_needed {p : ℕ} [Fact p.Prime] (h : needed p = true) : Covers p := by
  intro r
  by_cases hp : p < 1300
  · exact sixth_powers_small h hp r
  · exact sixth_powers_large p (Nat.le_of_not_gt hp) r

end

theorem OMA.solution : type_of% @OMA.S_oeis_a289631.main := by
  change
    (∀ p : ℕ, p.Prime → res p < p → p ≤ 223) ∧
      (∀ p : ℕ, p.Prime →
        (res (p ^ 2) < p ^ 2 ↔ p ∈ ({13, 37, 61, 73, 109} : Finset ℕ) ∨ p % 4 ≠ 1))
  constructor
  · intro p hp h
    let : Fact p.Prime := ⟨hp⟩
    by_contra! hgt
    exact (cover_iff_not_lt p).mp (covers_of_needed (by simp [needed,hgt])) h
  · intro p hp
    let : Fact p.Prime := ⟨hp⟩
    let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
    constructor
    · intro h
      by_contra! hn
      have hn' : exception p = false := by
        simpa [exception, Finset.mem_insert, Finset.mem_singleton] using hn.1
      have hneed : needed p = true := by simp [needed, hn', hn.2]
      exact (cover_iff_not_lt (p^2)).mp
        (cover_square_of_prime_cover hn.2 (covers_of_needed hneed)) h
    · intro h
      by_contra! hn
      have hc := (cover_iff_not_lt (p^2)).mpr (not_lt_of_ge hn)
      rcases h with he | hm
      · exact missing_at_exception he (cover_of_square hc)
      · rcases Nat.Prime.eq_two_or_odd hp with rfl | ho
        · exact (not_lt_of_ge hn) (by decide +kernel : res (2^2) < 2^2)
        · have hm3 : p % 4 = 3 := by omega
          exact missing_square_of_mod_three hm3 hc

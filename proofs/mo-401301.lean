import OMAStatements.S_mo_401301

namespace OMA.P_mo_401301

open OMA.S_mo_401301 Polynomial

section FieldSetup

private lemma char_ne_zero_of_coprime {p : ℕ} [_hp : Fact p.Prime]
    (F : Type) [Field F] [Fintype F] (hcop : Nat.Coprime p (Fintype.card F)) :
    (p : F) ≠ 0 := by
  have hq0 : ((Fintype.card F : ℕ) : F) = 0 := by
    rw [← nsmul_one]
    exact card_nsmul_eq_zero
  have hdvd : ringChar F ∣ Fintype.card F := ringChar.dvd hq0
  have : NeZero (ringChar F) := ⟨ne_zero_of_dvd_ne_zero Fintype.card_pos.ne' hdvd⟩
  have hrc_prime : Nat.Prime (ringChar F) := (CharP.char_is_prime_of_pos F (ringChar F)).out
  intro hp0
  have hdvd_p : ringChar F ∣ p := ringChar.dvd hp0
  have hdiv : ringChar F ∣ Nat.gcd p (Fintype.card F) := Nat.dvd_gcd hdvd_p hdvd
  rw [hcop] at hdiv
  exact hrc_prime.ne_one (Nat.eq_one_of_dvd_one hdiv)

private lemma add_pow_card_F {F : Type} [Field F] [Fintype F]
    (E : Type) [Field E] [Algebra F E] (x y : E) :
    (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F := by
  obtain ⟨r, -, hcard⟩ := FiniteField.card F (ringChar F)
  rw [hcard]
  have hdvd : ringChar F ∣ Fintype.card F := ringChar.dvd (by rw [← nsmul_one]; exact card_nsmul_eq_zero)
  have : NeZero (ringChar F) := ⟨ne_zero_of_dvd_ne_zero Fintype.card_pos.ne' hdvd⟩
  have : Fact (Nat.Prime (ringChar F)) := CharP.char_is_prime_of_pos F (ringChar F)
  have : CharP E (ringChar F) := charP_of_injective_algebraMap (algebraMap F E).injective (ringChar F)
  exact add_pow_char_pow x y (ringChar F) (r : ℕ)

private lemma pow_card_iterate_hom (F : Type) [Field F] [Fintype F]
    (E : Type) [Field E] [Algebra F E] (r : ℕ) :
    ∃ φ : E →+* E, (∀ x : E, φ x = x ^ (Fintype.card F ^ r)) ∧
      (∀ c : F, φ (algebraMap F E c) = algebraMap F E c) := by
  let f : E →+* E :=
    { toFun := fun x => x ^ Fintype.card F
      map_one' := one_pow _
      map_mul' := fun x y => mul_pow x y _
      map_zero' := zero_pow Fintype.card_pos.ne'
      map_add' := fun x y => add_pow_card_F E x y }
  induction r with
  | zero => exact ⟨RingHom.id E, fun x => by simp, fun _ => rfl⟩
  | succ r ih =>
    obtain ⟨g, hg_eq, hg_alg⟩ := ih
    refine ⟨f.comp g, fun x => ?_, fun c => ?_⟩
    · simp only [RingHom.coe_comp, Function.comp_apply, hg_eq]
      dsimp [f]
      rw [← pow_mul, ← pow_succ]
    · simp only [RingHom.coe_comp, Function.comp_apply, hg_alg]
      dsimp [f]
      rw [← map_pow, FiniteField.pow_card]

private lemma exists_primRoot_splittingField {p : ℕ} [hp : Fact p.Prime]
    (F : Type) [Field F] [Fintype F] (hcop : Nat.Coprime p (Fintype.card F)) :
    let E := SplittingField (X ^ p - 1 : F[X])
    ∃ ζ : E, IsPrimitiveRoot ζ p := by
  intro E
  classical
  have hpF : (p : F) ≠ 0 := char_ne_zero_of_coprime F hcop
  have hsep : Separable (X ^ p - 1 : F[X]) := by
    rw [← C_1]
    exact separable_X_pow_sub_C (1 : F) hpF one_ne_zero
  have hsepE : Separable ((X ^ p - 1 : F[X]).map (algebraMap F E)) := hsep.map
  have hsplits : ((X ^ p - 1 : F[X]).map (algebraMap F E)).Splits :=
    SplittingField.splits (X ^ p - 1 : F[X])
  have hdeg : ((X ^ p - 1 : F[X]).map (algebraMap F E)).natDegree = p := by
    rw [Polynomial.natDegree_map, ← C_1, natDegree_X_pow_sub_C]
  have hcard : ((X ^ p - 1 : F[X]).map (algebraMap F E)).roots.card = p :=
    hsplits.natDegree_eq_card_roots.symm.trans hdeg
  have hnodup : ((X ^ p - 1 : F[X]).map (algebraMap F E)).roots.Nodup :=
    Polynomial.nodup_roots hsepE
  have hp2 : 2 ≤ p := hp.out.two_le
  have hne0 : (X ^ p - 1 : F[X]) ≠ 0 := by
    rw [← C_1]
    exact X_pow_sub_C_ne_zero hp.out.pos (1 : F)
  have h1_mem : (1 : E) ∈ ((X ^ p - 1 : F[X]).map (algebraMap F E)).roots := by
    rw [mem_roots (Polynomial.map_ne_zero hne0)]
    simp [IsRoot]
  have hcard_erase : 0 < (((X ^ p - 1 : F[X]).map (algebraMap F E)).roots.erase (1 : E)).card := by
    rw [Multiset.card_erase_of_mem h1_mem, hcard]
    simp only [Nat.pred_eq_sub_one]
    omega
  obtain ⟨ζ, hζ_mem⟩ := Multiset.card_pos_iff_exists_mem.mp hcard_erase
  have hζ_ne1 : ζ ≠ 1 := (hnodup.mem_erase_iff).mp hζ_mem |>.1
  have hζ_roots : ζ ∈ ((X ^ p - 1 : F[X]).map (algebraMap F E)).roots :=
    Multiset.mem_of_mem_erase hζ_mem
  have hζ_pow : ζ ^ p = 1 := by
    rw [mem_roots (Polynomial.map_ne_zero hne0)] at hζ_roots
    simpa [IsRoot, sub_eq_zero] using hζ_roots
  have hζ_ord : orderOf ζ = p := orderOf_eq_prime hζ_pow hζ_ne1
  exact ⟨ζ, ⟨hζ_pow, fun l hl => hζ_ord ▸ orderOf_dvd_of_pow_eq_one hl⟩⟩

private lemma card_splittingField_eq {p : ℕ} [hp : Fact p.Prime]
    (F : Type) [Field F] [Fintype F] (hcop : Nat.Coprime p (Fintype.card F))
    [Fintype (SplittingField (X ^ p - 1 : F[X]))]
    (ζ : SplittingField (X ^ p - 1 : F[X])) (hζ : IsPrimitiveRoot ζ p) :
    Fintype.card (SplittingField (X ^ p - 1 : F[X])) =
      Fintype.card F ^ orderOf ((Fintype.card F : ℕ) : ZMod p) := by
  classical
  let E := SplittingField (X ^ p - 1 : F[X])
  let q := Fintype.card F
  let d := orderOf ((q : ℕ) : ZMod p)
  let m := Module.finrank F E
  have hq1 : 1 < q := Fintype.one_lt_card
  have hd_pos : 0 < d := by
    rw [orderOf_pos_iff]
    let u := ZMod.unitOfCoprime q hcop.symm
    have hfin : IsOfFinOrder u := isOfFinOrder_of_finite u
    rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
    obtain ⟨n, hn, hpow⟩ := hfin
    refine ⟨n, hn, ?_⟩
    have := congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) hpow
    simpa [u] using this
  have hm_pos : 0 < m := Module.finrank_pos
  have hcardE : Fintype.card E = q ^ m := Module.card_eq_pow_finrank
  have hζ_ne0 : ζ ≠ 0 := hζ.ne_zero hp.out.pos.ne'
  have hd_dvd_m : d ∣ m := by
    let uE : Eˣ := Units.mk0 ζ hζ_ne0
    have huE_pow : uE ^ p = 1 := Units.ext (by simpa [uE] using hζ.pow_eq_one)
    have huE_ne1 : uE ≠ 1 := fun h => hζ.ne_one hp.out.one_lt (congrArg Units.val h)
    have huE_ord : orderOf uE = p := orderOf_eq_prime huE_pow huE_ne1
    have hp_dvd : p ∣ q ^ m - 1 := by
      rw [← huE_ord, ← hcardE, ← Fintype.card_units]
      exact orderOf_dvd_card
    have hqm_pos : 1 ≤ q ^ m := Nat.one_le_pow _ _ hq1.le
    have hcast0 : ((q ^ m - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd
    have hpow_zmod : ((q : ℕ) : ZMod p) ^ m = 1 := by
      rw [Nat.cast_sub hqm_pos, sub_eq_zero] at hcast0
      simpa using hcast0
    exact orderOf_dvd_of_pow_eq_one hpow_zmod
  have hm_le_d : m ≤ d := by
    have hpow_d : ((q : ℕ) : ZMod p) ^ d = 1 := pow_orderOf_eq_one _
    have hqd_pos : 1 ≤ q ^ d := Nat.one_le_pow _ _ hq1.le
    have hp_dvd : p ∣ q ^ d - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hqd_pos, sub_eq_zero]
      simpa using hpow_d
    obtain ⟨t, ht⟩ := hp_dvd
    have hqd_eq : q ^ d = 1 + p * t := by omega
    obtain ⟨φ, hφ_eq, hφ_alg⟩ := pow_card_iterate_hom F E d
    let A : Subalgebra F E :=
      { carrier := {x : E | φ x = x}
        mul_mem' := fun {x y} hx hy => by dsimp at hx hy ⊢; rw [map_mul, hx, hy]
        one_mem' := by dsimp; rw [map_one]
        add_mem' := fun {x y} hx hy => by dsimp at hx hy ⊢; rw [map_add, hx, hy]
        zero_mem' := by dsimp; rw [map_zero]
        algebraMap_mem' := fun c => by dsimp; exact hφ_alg c }
    have hroots_mem : ∀ x ∈ (X ^ p - 1 : F[X]).rootSet E, x ∈ A := by
      intro x hx
      have hne0 : (X ^ p - 1 : F[X]) ≠ 0 := by
        rw [← C_1]; exact X_pow_sub_C_ne_zero hp.out.pos (1 : F)
      have hx_pow : x ^ p = 1 := by
        rw [mem_rootSet_of_ne hne0] at hx
        simpa [sub_eq_zero] using hx
      change φ x = x
      rw [hφ_eq, hqd_eq, pow_add, pow_one, pow_mul, hx_pow, one_pow, mul_one]
    have hA_top : A = ⊤ := by
      rw [eq_top_iff, ← SplittingField.adjoin_rootSet (X ^ p - 1 : F[X])]
      exact Algebra.adjoin_le hroots_mem
    have h_all : ∀ x : E, x ^ (q ^ d) = x := by
      intro x
      have hxA : x ∈ A := hA_top ▸ Algebra.mem_top
      change φ x = x at hxA
      rwa [hφ_eq] at hxA
    let Q : E[X] := X ^ (q ^ d) - X
    have hqd_gt1 : 1 < q ^ d := one_lt_pow₀ hq1 hd_pos.ne'
    have hQ_ne0 : Q ≠ 0 := by
      intro h0
      have := congrArg (fun f : E[X] => f.coeff (q ^ d)) h0
      simp only [Q, coeff_sub, coeff_X_pow, if_true, coeff_X_of_ne_one hqd_gt1.ne', sub_zero,
        coeff_zero, one_ne_zero] at this
    have hQ_deg : Q.natDegree ≤ q ^ d := by
      dsimp [Q]
      exact (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le _) (natDegree_X_le.trans hqd_gt1.le))
    have hcard_le : Fintype.card E ≤ q ^ d := by
      calc Fintype.card E = (Finset.univ : Finset E).card := rfl
        _ ≤ Q.roots.toFinset.card := Finset.card_le_card fun x _ => by
          rw [Multiset.mem_toFinset, mem_roots hQ_ne0, IsRoot, eval_sub, eval_X_pow, eval_X, sub_eq_zero]
          exact h_all x
        _ ≤ Q.roots.card := Multiset.toFinset_card_le _
        _ ≤ Q.natDegree := Polynomial.card_roots' Q
        _ ≤ q ^ d := hQ_deg
    rw [hcardE] at hcard_le
    exact (Nat.pow_le_pow_iff_right hq1).mp hcard_le
  have hm_eq : m = d := le_antisymm hm_le_d (Nat.le_of_dvd hm_pos hd_dvd_m)
  rw [hcardE, hm_eq]

end FieldSetup

section OrbitCounting

private def qSubgroup {p : ℕ} [Fact p.Prime] (q : ℕ) (hcop : Nat.Coprime p q) :
    Subgroup (ZMod p)ˣ :=
  Subgroup.zpowers (ZMod.unitOfCoprime q hcop.symm)

private lemma card_qSubgroup {p : ℕ} [Fact p.Prime] (q : ℕ) (hcop : Nat.Coprime p q)
    [Fintype (qSubgroup q hcop)] :
    Fintype.card (qSubgroup q hcop) = orderOf ((q : ℕ) : ZMod p) := by
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (Subgroup.zpowers (ZMod.unitOfCoprime q hcop.symm)) = orderOf ((q : ℕ) : ZMod p)
  rw [Nat.card_zpowers]
  let u := ZMod.unitOfCoprime q hcop.symm
  have h1 : orderOf u = orderOf (u : ZMod p) := (orderOf_units : orderOf (u : ZMod p) = orderOf u).symm
  simpa [u] using h1

private abbrev V1 (p : ℕ) := {v : ZMod p × ZMod p // v ≠ 0}

private lemma card_V1 {p : ℕ} [hp : Fact p.Prime] : Fintype.card (V1 p) = p ^ 2 - 1 := by
  dsimp [V1]
  rw [Fintype.card_subtype_compl, Fintype.card_prod, ZMod.card, ← sq]
  have h0 : Fintype.card {v : ZMod p × ZMod p // v = 0} = 1 := by
    exact Fintype.card_unique
  rw [h0]

private instance {p : ℕ} [Fact p.Prime] (q : ℕ) (hcop : Nat.Coprime p q) :
    MulAction (qSubgroup q hcop) (V1 p) where
  smul u v := ⟨(u.1.1 * v.1.1, u.1.1 * v.1.2), fun h => by
    apply v.2
    refine Prod.ext ?_ ?_
    · have h1 := congrArg Prod.fst h
      simpa using mul_left_cancel₀ u.1.isUnit.ne_zero (by simpa using h1)
    · have h2 := congrArg Prod.snd h
      simpa using mul_left_cancel₀ u.1.isUnit.ne_zero (by simpa using h2)⟩
  one_smul v := Subtype.ext (Prod.ext (by simp [HSMul.hSMul, SMul.smul]) (by simp [HSMul.hSMul, SMul.smul]))
  mul_smul u1 u2 v := Subtype.ext (Prod.ext (by simp [HSMul.hSMul, SMul.smul, mul_assoc])
    (by simp [HSMul.hSMul, SMul.smul, mul_assoc]))

private lemma smul_V1_free {p : ℕ} [Fact p.Prime] (q : ℕ) (hcop : Nat.Coprime p q)
    (u : qSubgroup q hcop) (v : V1 p) (h : u • v = v) : u = 1 := by
  have hv : v.1.1 ≠ 0 ∨ v.1.2 ≠ 0 := by
    by_contra h0
    push Not at h0
    exact v.2 (Prod.ext h0.1 h0.2)
  have hval : (u.1 : ZMod p) = 1 := by
    rcases hv with h1 | h2
    · have := congrArg (fun x : V1 p => x.1.1) h
      change (u.1 : ZMod p) * v.1.1 = v.1.1 at this
      exact mul_right_cancel₀ h1 (by simpa using this)
    · have := congrArg (fun x : V1 p => x.1.2) h
      change (u.1 : ZMod p) * v.1.2 = v.1.2 at this
      exact mul_right_cancel₀ h2 (by simpa using this)
  exact Subtype.ext (Units.ext hval)

private abbrev SOrbit {p : ℕ} [Fact p.Prime] (q : ℕ) (hcop : Nat.Coprime p q) :=
  Quotient (MulAction.orbitRel (qSubgroup q hcop) (V1 p))

private lemma card_SOrbit {p : ℕ} [Fact p.Prime] (q : ℕ) (hcop : Nat.Coprime p q)
    [Fintype (SOrbit q hcop)] :
    Fintype.card (SOrbit q hcop) = (p ^ 2 - 1) / orderOf ((q : ℕ) : ZMod p) := by
  classical
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (qSubgroup q hcop) (V1 p)
  rw [Finset.sum_eq_single (1 : qSubgroup q hcop)] at hburn
  · have h1 : MulAction.fixedBy (V1 p) (1 : qSubgroup q hcop) = Set.univ := by
      ext v; simp
    rw [Fintype.card_eq_nat_card, h1, Nat.card_eq_fintype_card, Fintype.card_setUniv, card_V1,
      card_qSubgroup, Fintype.card_eq_nat_card] at hburn
    have hd_pos : 0 < orderOf ((q : ℕ) : ZMod p) := by
      rw [← card_qSubgroup q hcop]
      exact Fintype.card_pos
    rw [Fintype.card_eq_nat_card, hburn, Nat.mul_div_cancel _ hd_pos]
  · intro g _ hg
    have he : MulAction.fixedBy (V1 p) g = ∅ := by
      ext v; simp only [MulAction.mem_fixedBy, Set.mem_empty_iff_false, iff_false]
      intro hfv
      exact hg (smul_V1_free q hcop g v hfv)
    rw [Fintype.card_eq_nat_card, he]; simp
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private abbrev V2 (p : ℕ) := {b : ZMod p → ZMod p // ¬ ∀ i j : ZMod p, b i = b j}

private lemma card_V2 {p : ℕ} [hp : Fact p.Prime] : Fintype.card (V2 p) = p ^ p - p := by
  classical
  dsimp [V2]
  rw [Fintype.card_subtype_compl, Fintype.card_fun, ZMod.card]
  have heq : Fintype.card {b : ZMod p → ZMod p // ∀ i j : ZMod p, b i = b j} = p := by
    conv_rhs => rw [← ZMod.card p]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun b => b.1 0
        invFun := fun c => ⟨fun _ => c, fun _ _ => rfl⟩
        left_inv := fun b => Subtype.ext (funext fun i => (b.2 i 0).symm)
        right_inv := fun _ => rfl }
  rw [heq]

private abbrev H2 {p : ℕ} [Fact p.Prime] (q : ℕ) (hcop : Nat.Coprime p q) :=
  Multiplicative (ZMod p) × qSubgroup q hcop

private instance {p : ℕ} [Fact p.Prime] (q : ℕ) (hcop : Nat.Coprime p q) :
    MulAction (H2 q hcop) (V2 p) where
  smul h b := ⟨fun i => h.2.1.1 * b.1 (i - Multiplicative.toAdd h.1), fun hconst => by
    apply b.2
    intro i j
    have hij := hconst (i + Multiplicative.toAdd h.1) (j + Multiplicative.toAdd h.1)
    dsimp at hij
    simp only [add_sub_cancel_right] at hij
    exact mul_left_cancel₀ h.2.1.isUnit.ne_zero hij⟩
  one_smul b := Subtype.ext (funext fun i => by simp [HSMul.hSMul, SMul.smul])
  mul_smul h1 h2 b := Subtype.ext (funext fun i => by
    simp only [HSMul.hSMul, SMul.smul, Prod.fst_mul, Prod.snd_mul, toAdd_mul, Subgroup.coe_mul,
      Units.val_mul]
    rw [sub_sub, mul_assoc, add_comm (Multiplicative.toAdd h1.1)])

private lemma smul_V2_free {p : ℕ} [hp : Fact p.Prime] (q : ℕ) (hcop : Nat.Coprime p q)
    (h : H2 q hcop) (b : V2 p) (hsmul : h • b = b) : h = 1 := by
  have hb_ne0 : ∃ i0 : ZMod p, b.1 i0 ≠ 0 := by
    by_contra h0
    push Not at h0
    exact b.2 fun i j => by rw [h0 i, h0 j]
  obtain ⟨i0, hi0⟩ := hb_ne0
  let k := Multiplicative.toAdd h.1
  let u := h.2.1
  have hstep : ∀ i : ZMod p, (u : ZMod p) * b.1 (i - k) = b.1 i := fun i =>
    congrFun (congrArg Subtype.val hsmul) i
  have hpow_step : ∀ n : ℕ, ∀ i : ZMod p, (u : ZMod p) ^ n * b.1 (i - (n : ZMod p) * k) = b.1 i := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      rw [pow_succ, mul_assoc, Nat.cast_succ, add_mul, one_mul, sub_add_eq_sub_sub, hstep, ih]
  have hu_pow_p : u ^ p = 1 := by
    have h1 := hpow_step p i0
    simp only [ZMod.natCast_self, zero_mul, sub_zero] at h1
    have h2 : ((u : ZMod p) ^ p) = 1 := mul_right_cancel₀ hi0 (by simpa using h1)
    exact Units.ext h2
  have hu_pow_pm1 : u ^ (p - 1) = 1 := by
    have hcard_u : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    rw [← hcard_u]
    exact pow_card_eq_one
  have hu_eq1 : u = 1 := by
    have hsub : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.pos).symm
    have hmul : u ^ (p - 1) * u = 1 := by rw [← pow_succ, ← hsub, hu_pow_p]
    rwa [hu_pow_pm1, one_mul] at hmul
  have hk_step : ∀ i : ZMod p, b.1 (i - k) = b.1 i := fun i => by
    have h1 := hstep i
    rw [hu_eq1, Units.val_one, one_mul] at h1
    exact h1
  have hk_pow : ∀ n : ℕ, ∀ i : ZMod p, b.1 (i - (n : ZMod p) * k) = b.1 i := fun n i => by
    have h1 := hpow_step n i
    rw [hu_eq1, Units.val_one, one_pow, one_mul] at h1
    exact h1
  have hk_eq0 : k = 0 := by
    by_contra hk0
    have hconst : ∀ i j : ZMod p, b.1 i = b.1 j := by
      have hall0 : ∀ j : ZMod p, b.1 j = b.1 0 := by
        intro j
        let t : ZMod p := -j * k⁻¹
        have ht : (t.val : ZMod p) = t := ZMod.natCast_zmod_val t
        have hidx : 0 - (t.val : ZMod p) * k = j := by
          rw [ht]
          dsimp [t]
          rw [zero_sub, neg_mul, neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hk0, mul_one]
        have := hk_pow t.val 0
        rwa [hidx] at this
      intro i j; rw [hall0 i, hall0 j]
    exact b.2 hconst
  exact Prod.ext hk_eq0 (Subtype.ext hu_eq1)

private abbrev TOrbit {p : ℕ} [Fact p.Prime] (q : ℕ) (hcop : Nat.Coprime p q) :=
  Quotient (MulAction.orbitRel (H2 q hcop) (V2 p))

private lemma card_TOrbit {p : ℕ} [hp : Fact p.Prime] (q : ℕ) (hcop : Nat.Coprime p q)
    [Fintype (TOrbit q hcop)] :
    Fintype.card (TOrbit q hcop) = (p ^ (p - 1) - 1) / orderOf ((q : ℕ) : ZMod p) := by
  classical
  let : ∀ g : H2 q hcop, Fintype (MulAction.fixedBy (V2 p) g) := fun _ => Fintype.ofFinite _
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (H2 q hcop) (V2 p)
  have hcardH2 : Fintype.card (H2 q hcop) = p * orderOf ((q : ℕ) : ZMod p) := by
    rw [Fintype.card_prod]
    have hcardM : Fintype.card (Multiplicative (ZMod p)) = p := by
      let eqM : Multiplicative (ZMod p) ≃ ZMod p :=
        ⟨Multiplicative.toAdd, Multiplicative.ofAdd, fun _ => rfl, fun _ => rfl⟩
      rw [Fintype.card_congr eqM, ZMod.card]
    rw [hcardM, card_qSubgroup]
  rw [Finset.sum_eq_single (1 : H2 q hcop)] at hburn
  · have h1 : MulAction.fixedBy (V2 p) (1 : H2 q hcop) = Set.univ := by
      ext v; simp
    rw [Fintype.card_eq_nat_card, h1, Nat.card_eq_fintype_card, Fintype.card_setUniv, card_V2,
      hcardH2, Fintype.card_eq_nat_card] at hburn
    have hd_pos : 0 < orderOf ((q : ℕ) : ZMod p) := by
      rw [← card_qSubgroup q hcop]
      exact Fintype.card_pos
    have hpow_fac : p ^ p - p = p * (p ^ (p - 1) - 1) := by
      have hsub : (p - 1) + 1 = p := Nat.sub_add_cancel hp.out.pos
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ', hsub]
    rw [hpow_fac] at hburn
    have hdiv : Nat.card (TOrbit q hcop) = (p * (p ^ (p - 1) - 1)) / (p * orderOf ((q : ℕ) : ZMod p)) := by
      rw [hburn, Nat.mul_div_cancel _ (mul_pos hp.out.pos hd_pos)]
    rw [Fintype.card_eq_nat_card, hdiv, Nat.mul_div_mul_left _ _ hp.out.pos]
  · intro g _ hg
    have he : MulAction.fixedBy (V2 p) g = ∅ := by
      ext v; simp only [MulAction.mem_fixedBy, Set.mem_empty_iff_false, iff_false]
      intro hfv
      exact hg (smul_V2_free q hcop g v hfv)
    rw [Fintype.card_eq_nat_card, he]; simp
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

end OrbitCounting

section MainAlgebra

private def zetaPow {p : ℕ} [Fact p.Prime] {E : Type} [Field E] (ζ : E) (a : ZMod p) : E :=
  ζ ^ a.val

private lemma zetaPow_zero {p : ℕ} [Fact p.Prime] {E : Type} [Field E] (ζ : E) :
    zetaPow ζ (0 : ZMod p) = 1 := by
  simp [zetaPow]

private lemma zetaPow_nat {p : ℕ} [hp : Fact p.Prime] {E : Type} [Field E]
    (ζ : E) (hζ : ζ ^ p = 1) (n : ℕ) : zetaPow ζ (n : ZMod p) = ζ ^ n := by
  dsimp [zetaPow]
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hζ, one_pow, one_mul]

private lemma zetaPow_add {p : ℕ} [hp : Fact p.Prime] {E : Type} [Field E]
    (ζ : E) (hζ : ζ ^ p = 1) (a b : ZMod p) :
    zetaPow ζ (a + b) = zetaPow ζ a * zetaPow ζ b := by
  have ha : (a.val : ZMod p) = a := ZMod.natCast_zmod_val a
  have hb : (b.val : ZMod p) = b := ZMod.natCast_zmod_val b
  calc zetaPow ζ (a + b) = zetaPow ζ (((a.val + b.val : ℕ) : ZMod p)) := by
        congr 1; push_cast; rw [ha, hb]
    _ = ζ ^ (a.val + b.val) := zetaPow_nat ζ hζ (a.val + b.val)
    _ = zetaPow ζ a * zetaPow ζ b := by rw [pow_add]; rfl

private lemma zetaPow_sum {p : ℕ} [hp : Fact p.Prime] {E : Type} [Field E]
    (ζ : E) (hζ : ζ ^ p = 1) {ι : Type*} (s : Finset ι) (f : ι → ZMod p) :
    zetaPow ζ (∑ i ∈ s, f i) = ∏ i ∈ s, zetaPow ζ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [zetaPow_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, zetaPow_add ζ hζ, ih]

private lemma zetaPow_neg {p : ℕ} [hp : Fact p.Prime] {E : Type} [Field E]
    (ζ : E) (hζ : ζ ^ p = 1) (a : ZMod p) :
    zetaPow ζ (-a) = (zetaPow ζ a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← zetaPow_add ζ hζ, neg_add_cancel, zetaPow_zero]

private lemma zetaPow_mul_pow {p : ℕ} [hp : Fact p.Prime] {E : Type} [Field E]
    (ζ : E) (hζ : ζ ^ p = 1) (a : ZMod p) (n : ℕ) :
    (zetaPow ζ a) ^ n = zetaPow ζ ((n : ZMod p) * a) := by
  induction n with
  | zero => simp [zetaPow_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← zetaPow_add ζ hζ]
    congr 1
    push_cast; ring

private lemma sum_zetaPow_mul {p : ℕ} [hp : Fact p.Prime] {E : Type} [Field E]
    (ζ : E) (hζ : IsPrimitiveRoot ζ p) (_hpE : (p : E) ≠ 0) (c : ZMod p) :
    ∑ x : ZMod p, zetaPow ζ (x * c) = if c = 0 then (p : E) else 0 := by
  split_ifs with hc
  · subst hc; simp [zetaPow_zero, ZMod.card]
  · have h1 : zetaPow ζ c ≠ 1 := by
      intro heq
      dsimp [zetaPow] at heq
      have hdvd : p ∣ c.val := (hζ.pow_eq_one_iff_dvd c.val).mp heq
      have h0 : c = 0 := by
        rw [← ZMod.natCast_zmod_val c, ZMod.natCast_eq_zero_iff]
        exact hdvd
      exact hc h0
    have hshift : ∑ x : ZMod p, zetaPow ζ ((x + 1) * c) = ∑ x : ZMod p, zetaPow ζ (x * c) :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl
    have hmul : zetaPow ζ c * ∑ x : ZMod p, zetaPow ζ (x * c) =
        ∑ x : ZMod p, zetaPow ζ (x * c) := by
      rw [Finset.mul_sum]
      calc ∑ x : ZMod p, zetaPow ζ c * zetaPow ζ (x * c)
          = ∑ x : ZMod p, zetaPow ζ ((x + 1) * c) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← zetaPow_add ζ hζ.pow_eq_one]
            congr 1; ring
        _ = ∑ x : ZMod p, zetaPow ζ (x * c) := hshift
    have hsub : (1 - zetaPow ζ c) * ∑ x : ZMod p, zetaPow ζ (x * c) = 0 := by
      linear_combination -hmul
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr h1.symm)

private lemma sum_zetaPow_fun {p : ℕ} [hp : Fact p.Prime] {E : Type} [Field E]
    (ζ : E) (hζ : IsPrimitiveRoot ζ p) (hpE : (p : E) ≠ 0) (v : ZMod p → ZMod p) :
    ∑ b : ZMod p → ZMod p, zetaPow ζ (∑ i : ZMod p, b i * v i) =
      if v = 0 then (p : E) ^ p else 0 := by
  have hrewrite : ∑ b : ZMod p → ZMod p, zetaPow ζ (∑ i : ZMod p, b i * v i) =
      ∑ b : ZMod p → ZMod p, ∏ i : ZMod p, zetaPow ζ (b i * v i) :=
    Finset.sum_congr rfl fun b _ => zetaPow_sum ζ hζ.pow_eq_one Finset.univ (fun i => b i * v i)
  rw [hrewrite, ← Fintype.prod_sum (fun (i : ZMod p) (x : ZMod p) => zetaPow ζ (x * v i))]
  split_ifs with hv
  · subst hv
    simp [zetaPow_zero, ZMod.card]
  · have hex : ∃ i0 : ZMod p, v i0 ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hv (funext h0)
    obtain ⟨i0, hi0⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i0)
    rw [sum_zetaPow_mul ζ hζ hpE (v i0), if_neg hi0]

private noncomputable def rep1 {p : ℕ} [Fact p.Prime] {F E : Type} [Field F] [Fintype F] [Field E]
    (hcop : Nat.Coprime p (Fintype.card F)) (ζ : E) (hζ : ζ ^ p = 1)
    (s : SOrbit (Fintype.card F) hcop) : WreathCyclic p →* E where
  toFun x :=
    let v := Quotient.out s
    zetaPow ζ (v.1.1 * (∑ i : ZMod p, x.base i) + v.1.2 * x.top)
  map_one' := by simp [zetaPow_zero, show (1 : WreathCyclic p).base = 0 from rfl,
    show (1 : WreathCyclic p).top = 0 from rfl]
  map_mul' x y := by
    dsimp only
    rw [← zetaPow_add ζ hζ]
    congr 1
    have hx : (x * y).base = x.base + fun i => y.base (i - x.top) := rfl
    have hxt : (x * y).top = x.top + y.top := rfl
    have hsum : ∑ i : ZMod p, (x * y).base i = (∑ i : ZMod p, x.base i) + (∑ i : ZMod p, y.base i) := by
      rw [hx]
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      congr 1
      exact Fintype.sum_equiv (Equiv.subRight x.top) _ _ fun _ => rfl
    rw [hsum, hxt]
    ring

private noncomputable def rep2 {p : ℕ} [Fact p.Prime] {F E : Type} [Field F] [Fintype F] [Field E]
    (hcop : Nat.Coprime p (Fintype.card F)) (ζ : E) (hζ : ζ ^ p = 1)
    (t : TOrbit (Fintype.card F) hcop) : WreathCyclic p →* Matrix (ZMod p) (ZMod p) E where
  toFun x :=
    let b := Quotient.out t
    Matrix.of fun r c => if r = c + x.top then zetaPow ζ (∑ i : ZMod p, b.1 (i - r) * x.base i) else 0
  map_one' := by
    ext r c
    have h1b : (1 : WreathCyclic p).base = 0 := rfl
    have h1t : (1 : WreathCyclic p).top = 0 := rfl
    simp only [Matrix.of_apply, h1b, h1t, add_zero, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, zetaPow_zero, Matrix.one_apply]
  map_mul' x y := by
    ext r c
    dsimp only
    rw [Matrix.mul_apply]
    have hxyb : (x * y).base = x.base + fun i => y.base (i - x.top) := rfl
    have hxyt : (x * y).top = x.top + y.top := rfl
    simp only [Matrix.of_apply]
    have hrhs : (∑ m : ZMod p,
        (if r = m + x.top then zetaPow ζ (∑ i : ZMod p, (Quotient.out t).1 (i - r) * x.base i) else 0) *
        (if m = c + y.top then zetaPow ζ (∑ i : ZMod p, (Quotient.out t).1 (i - m) * y.base i) else 0)) =
        (if r = (c + y.top) + x.top then zetaPow ζ (∑ i : ZMod p, (Quotient.out t).1 (i - r) * x.base i) else 0) *
        zetaPow ζ (∑ i : ZMod p, (Quotient.out t).1 (i - (c + y.top)) * y.base i) := by
      rw [Finset.sum_eq_single (c + y.top)]
      · rw [if_pos rfl]
      · intro m _ hm
        rw [if_neg hm, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hrhs]
    by_cases hrc : r = c + (x * y).top
    · have h1 : r = (c + y.top) + x.top := by rw [hrc, hxyt]; ring
      rw [if_pos hrc, if_pos h1, ← zetaPow_add ζ hζ]
      congr 1
      rw [hxyb]
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      congr 1
      refine Fintype.sum_equiv (Equiv.subRight x.top) _ _ fun i => ?_
      have hsub : i - x.top - (c + y.top) = i - r := by
        rw [h1]; ring
      change (Quotient.out t).1 (i - r) * y.base (i - x.top) =
        (Quotient.out t).1 (i - x.top - (c + y.top)) * y.base (i - x.top)
      rw [hsub]
    · have h1 : r ≠ (c + y.top) + x.top := by intro hh; apply hrc; rw [hh, hxyt]; ring
      rw [if_neg hrc, if_neg h1, zero_mul]

private lemma zpow_eq_pow_nat {G : Type*} [Group G] (g : G) {d : ℕ} (hd : 0 < d) (hd1 : g ^ d = 1) (z : ℤ) :
    ∃ m : ℕ, g ^ m = g ^ z := by
  cases z with
  | ofNat n =>
    refine ⟨n, ?_⟩
    change g ^ n = g ^ (n : ℤ)
    rw [zpow_natCast]
  | negSucc n =>
    refine ⟨(n + 1) * d - (n + 1), ?_⟩
    have hle : n + 1 ≤ (n + 1) * d := Nat.le_mul_of_pos_right (n + 1) hd
    have hns : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
    rw [hns, zpow_neg, zpow_natCast]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, Nat.sub_add_cancel hle, mul_comm, pow_mul, hd1, one_pow]

private theorem wedderburn_isom {p : ℕ} [hp : Fact p.Prime]
    (F : Type) [Field F] [Fintype F] (hcop : Nat.Coprime p (Fintype.card F)) :
    let d := orderOf ((Fintype.card F : ℕ) : ZMod p)
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E),
      Fintype.card E = (Fintype.card F) ^ d ∧
      Nonempty (MonoidAlgebra F (WreathCyclic p) ≃ₐ[F]
        F × (Fin ((p ^ 2 - 1) / d) → E) ×
          (Fin ((p ^ (p - 1) - 1) / d) → Matrix (Fin p) (Fin p) E)) := by
  classical
  let E := SplittingField (X ^ p - 1 : F[X])
  let : Fintype E := Fintype.ofFinite E
  obtain ⟨ζ, hζ⟩ := exists_primRoot_splittingField F hcop
  have hcardE : Fintype.card E = Fintype.card F ^ orderOf ((Fintype.card F : ℕ) : ZMod p) :=
    card_splittingField_eq F hcop ζ hζ
  let q := Fintype.card F
  let d := orderOf ((q : ℕ) : ZMod p)
  have hpF : (p : F) ≠ 0 := char_ne_zero_of_coprime F hcop
  have hpE : (p : E) ≠ 0 := by
    have := (algebraMap F E).injective.ne hpF
    simpa using this
  let S := SOrbit q hcop
  let T := TOrbit q hcop
  let : Fintype S := Fintype.ofFinite S
  let : Fintype T := Fintype.ofFinite T
  let Target := F × (S → E) × (T → Matrix (ZMod p) (ZMod p) E)
  let monHom : WreathCyclic p →* Target :=
    { toFun := fun x => (1, fun s => rep1 hcop ζ hζ.pow_eq_one s x, fun t => rep2 hcop ζ hζ.pow_eq_one t x)
      map_one' := Prod.ext rfl (Prod.ext (by ext s; simp) (by ext t; simp))
      map_mul' := fun x y => Prod.ext (one_mul (1 : F)).symm
        (Prod.ext (funext fun s => (rep1 hcop ζ hζ.pow_eq_one s).map_mul x y)
                  (funext fun t => (rep2 hcop ζ hζ.pow_eq_one t).map_mul x y)) }
  let Ψ : MonoidAlgebra F (WreathCyclic p) →ₐ[F] Target :=
    MonoidAlgebra.lift F Target (WreathCyclic p) monHom
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    let yF : WreathCyclic p →₀ F := y.coeff
    have hy0 : (Ψ y).1 = 0 := congrArg Prod.fst hy
    have hy1 : ∀ s : S, (Ψ y).2.1 s = 0 := fun s => congrFun (congrArg (fun z : Target => z.2.1) hy) s
    have hy2 : ∀ t : T, (Ψ y).2.2 t = 0 := fun t => congrFun (congrArg (fun z : Target => z.2.2) hy) t
    have hΨ_eval : ∀ x : MonoidAlgebra F (WreathCyclic p),
        Ψ x = ∑ g : WreathCyclic p, x.coeff g • monHom g := fun x => by
      dsimp [Ψ]
      rw [MonoidAlgebra.lift_apply]
      exact Finsupp.sum_fintype _ _ (fun _ => zero_smul _ _)
    have hy_sum := hΨ_eval y
    rw [hy] at hy_sum
    have h0_sum : ∑ g : WreathCyclic p, yF g = 0 := by
      have h := congrArg Prod.fst hy_sum.symm
      rw [Prod.fst_sum] at h
      refine h.symm.trans ?_ |>.symm
      refine Finset.sum_congr rfl fun g _ => ?_
      change yF g • (1 : F) = yF g
      rw [smul_eq_mul, mul_one]
    have h1_sum : ∀ s : S, ∑ g : WreathCyclic p, algebraMap F E (yF g) * rep1 hcop ζ hζ.pow_eq_one s g = 0 := by
      intro s
      have h := congrFun (congrArg (fun z : Target => z.2.1) hy_sum.symm) s
      rw [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply] at h
      refine h.symm.trans ?_ |>.symm
      refine Finset.sum_congr rfl fun g _ => ?_
      change yF g • rep1 hcop ζ hζ.pow_eq_one s g = algebraMap F E (yF g) * rep1 hcop ζ hζ.pow_eq_one s g
      rw [Algebra.smul_def]
    have h2_sum : ∀ t : T, ∑ g : WreathCyclic p, algebraMap F E (yF g) • rep2 hcop ζ hζ.pow_eq_one t g = 0 := by
      intro t
      have h := congrFun (congrArg (fun z : Target => z.2.2) hy_sum.symm) t
      rw [Prod.snd_sum, Prod.snd_sum, Finset.sum_apply] at h
      refine h.symm.trans ?_ |>.symm
      refine Finset.sum_congr rfl fun g _ => ?_
      change yF g • rep2 hcop ζ hζ.pow_eq_one t g = algebraMap F E (yF g) • rep2 hcop ζ hζ.pow_eq_one t g
      rw [← algebraMap_smul E]
    have hall_1 : ∀ c j : ZMod p,
        ∑ g : WreathCyclic p, algebraMap F E (yF g) * zetaPow ζ (c * (∑ i : ZMod p, g.base i) + j * g.top) = 0 := by
      intro c j
      by_cases hcj : (c, j) = 0
      · have hc : c = 0 := congrArg Prod.fst hcj
        have hj : j = 0 := congrArg Prod.snd hcj
        rw [hc, hj]
        simp only [zero_mul, add_zero, zetaPow_zero, mul_one]
        rw [← map_sum, h0_sum, map_zero]
      · let v : V1 p := ⟨(c, j), hcj⟩
        let s : S := Quotient.mk (MulAction.orbitRel (qSubgroup q hcop) (V1 p)) v
        have hrel : v ∈ MulAction.orbit (qSubgroup q hcop) (Quotient.out s) :=
          Quotient.exact (Quotient.out_eq s).symm
        obtain ⟨u, hu⟩ := hrel
        have hu_mem : u.1 ∈ Subgroup.zpowers (ZMod.unitOfCoprime q hcop.symm) := u.2
        rw [Subgroup.mem_zpowers_iff] at hu_mem
        obtain ⟨z, hz⟩ := hu_mem
        have hd_pos : 0 < d := by dsimp [d]; rw [← card_qSubgroup q hcop]; exact Fintype.card_pos
        have hord : (ZMod.unitOfCoprime q hcop.symm) ^ d = 1 := by
          ext; simp [d, pow_orderOf_eq_one]
        obtain ⟨m, hm_eq⟩ := zpow_eq_pow_nat (ZMod.unitOfCoprime q hcop.symm) hd_pos hord z
        rw [hz] at hm_eq
        have hc_eq : c = ((q : ℕ) : ZMod p) ^ m * (Quotient.out s).1.1 := by
          have := congrArg (fun x : V1 p => x.1.1) hu
          dsimp [HSMul.hSMul, SMul.smul, v] at this
          rw [← this, ← hm_eq]
          simp
        have hj_eq : j = ((q : ℕ) : ZMod p) ^ m * (Quotient.out s).1.2 := by
          have := congrArg (fun x : V1 p => x.1.2) hu
          dsimp [HSMul.hSMul, SMul.smul, v] at this
          rw [← this, ← hm_eq]
          simp
        obtain ⟨φ, hφ_eq, hφ_alg⟩ := pow_card_iterate_hom F E m
        have hstep := congrArg φ (h1_sum s)
        rw [map_sum, map_zero] at hstep
        refine hstep.symm.trans ?_ |>.symm
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [map_mul, hφ_alg]
        congr 1
        dsimp [rep1]
        rw [hφ_eq, zetaPow_mul_pow ζ hζ.pow_eq_one]
        congr 1
        rw [hc_eq, hj_eq]
        push_cast; ring
    have hall_1k : ∀ (c k0 : ZMod p),
        ∑ a : ZMod p → ZMod p, algebraMap F E (yF ⟨a, k0⟩) * zetaPow ζ (∑ i : ZMod p, a i * c) = 0 := by
      intro c k0
      have hsumj : ∑ j : ZMod p, zetaPow ζ (-j * k0) *
          (∑ g : WreathCyclic p, algebraMap F E (yF g) * zetaPow ζ (c * (∑ i : ZMod p, g.base i) + j * g.top)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hall_1 c j, mul_zero]
      have hsplit : ∀ j : ZMod p,
          (∑ g : WreathCyclic p, algebraMap F E (yF g) * zetaPow ζ (c * (∑ i : ZMod p, g.base i) + j * g.top)) =
          ∑ k : ZMod p, ∑ a : ZMod p → ZMod p,
            algebraMap F E (yF ⟨a, k⟩) * zetaPow ζ (c * (∑ i : ZMod p, a i) + j * k) := fun j => by
        let eqW : WreathCyclic p ≃ (ZMod p → ZMod p) × ZMod p :=
          ⟨fun x => (x.base, x.top), fun x => ⟨x.1, x.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
        have h1 := Fintype.sum_equiv eqW
          (fun g => algebraMap F E (yF g) * zetaPow ζ (c * (∑ i : ZMod p, g.base i) + j * g.top))
          (fun p' => algebraMap F E (yF ⟨p'.1, p'.2⟩) * zetaPow ζ (c * (∑ i : ZMod p, p'.1 i) + j * p'.2))
          (fun ⟨_, _⟩ => rfl)
        rw [h1, Fintype.sum_prod_type_right]
      simp_rw [hsplit] at hsumj
      have hsumj' : ∑ j : ZMod p, ∑ k : ZMod p, zetaPow ζ (-j * k0) *
          (∑ a : ZMod p → ZMod p, algebraMap F E (yF ⟨a, k⟩) * zetaPow ζ (c * (∑ i : ZMod p, a i) + j * k)) = 0 := by
        rw [← hsumj]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_comm] at hsumj'
      have hcol : ∑ k : ZMod p, (∑ a : ZMod p → ZMod p, algebraMap F E (yF ⟨a, k⟩) * zetaPow ζ (c * (∑ i, a i))) *
          (∑ j : ZMod p, zetaPow ζ (j * (k - k0))) = 0 := by
        rw [← hsumj']
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_assoc, mul_left_comm (zetaPow ζ (-j * k0))]
        congr 1
        rw [← zetaPow_add ζ hζ.pow_eq_one, ← zetaPow_add ζ hζ.pow_eq_one]
        congr 1; ring
      have hdiag : ∑ k : ZMod p, (∑ a : ZMod p → ZMod p, algebraMap F E (yF ⟨a, k⟩) * zetaPow ζ (c * (∑ i, a i))) *
          (∑ j : ZMod p, zetaPow ζ (j * (k - k0))) =
          (∑ a : ZMod p → ZMod p, algebraMap F E (yF ⟨a, k0⟩) * zetaPow ζ (c * (∑ i, a i))) * (p : E) := by
        rw [Finset.sum_eq_single k0]
        · simp only [sub_self, mul_zero, zetaPow_zero, Finset.sum_const, Finset.card_univ,
            ZMod.card, nsmul_eq_mul, mul_one]
        · intro k _ hk
          rw [sum_zetaPow_mul ζ hζ hpE (k - k0), if_neg (sub_ne_zero.mpr hk), mul_zero]
        · intro hk0; exact (hk0 (Finset.mem_univ _)).elim
      rw [hdiag] at hcol
      have hres := (mul_eq_zero.mp hcol).resolve_right hpE
      refine hres.symm.trans ?_ |>.symm
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hall_2k : ∀ (b : V2 p) (k0 : ZMod p),
        ∑ a : ZMod p → ZMod p, algebraMap F E (yF ⟨a, k0⟩) * zetaPow ζ (∑ i : ZMod p, b.1 i * a i) = 0 := by
      intro b k0
      let t : T := Quotient.mk (MulAction.orbitRel (H2 q hcop) (V2 p)) b
      have hrel : b ∈ MulAction.orbit (H2 q hcop) (Quotient.out t) :=
        Quotient.exact (Quotient.out_eq t).symm
      obtain ⟨hH, hhH⟩ := hrel
      let s0 := Multiplicative.toAdd hH.1
      have hu_mem : hH.2.1 ∈ Subgroup.zpowers (ZMod.unitOfCoprime q hcop.symm) := hH.2.2
      rw [Subgroup.mem_zpowers_iff] at hu_mem
      obtain ⟨z, hz⟩ := hu_mem
      have hd_pos : 0 < d := by dsimp [d]; rw [← card_qSubgroup q hcop]; exact Fintype.card_pos
      have hord : (ZMod.unitOfCoprime q hcop.symm) ^ d = 1 := by
        ext; simp [d, pow_orderOf_eq_one]
      obtain ⟨m, hm_eq⟩ := zpow_eq_pow_nat (ZMod.unitOfCoprime q hcop.symm) hd_pos hord z
      rw [hz] at hm_eq
      have hb_eq : ∀ i : ZMod p, b.1 i = ((q : ℕ) : ZMod p) ^ m * (Quotient.out t).1 (i - s0) := fun i => by
        have := congrFun (congrArg Subtype.val hhH) i
        dsimp [HSMul.hSMul, SMul.smul] at this
        rw [← this, ← hm_eq]
        simp [s0]
      have hentry := congrFun (congrFun (h2_sum t) s0) (s0 - k0)
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hentry
      dsimp [rep2] at hentry
      let eqW : WreathCyclic p ≃ (ZMod p → ZMod p) × ZMod p :=
        ⟨fun x => (x.base, x.top), fun x => ⟨x.1, x.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
      have hentry_eq := Fintype.sum_equiv eqW
        (fun g => algebraMap F E (yF g) *
          (if s0 = (s0 - k0) + g.top then zetaPow ζ (∑ i, (Quotient.out t).1 (i - s0) * g.base i) else 0))
        (fun p' => algebraMap F E (yF ⟨p'.1, p'.2⟩) *
          (if s0 = (s0 - k0) + p'.2 then zetaPow ζ (∑ i, (Quotient.out t).1 (i - s0) * p'.1 i) else 0))
        (fun ⟨_, _⟩ => rfl)
      rw [hentry_eq, Fintype.sum_prod_type_right] at hentry
      have hsingle : ∑ k : ZMod p, ∑ a : ZMod p → ZMod p, algebraMap F E (yF ⟨a, k⟩) *
          (if s0 = (s0 - k0) + k then zetaPow ζ (∑ i, (Quotient.out t).1 (i - s0) * a i) else 0) =
          ∑ a : ZMod p → ZMod p, algebraMap F E (yF ⟨a, k0⟩) *
            zetaPow ζ (∑ i, (Quotient.out t).1 (i - s0) * a i) := by
        rw [Finset.sum_eq_single k0]
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [if_pos (by ring)]
        · intro k _ hk
          refine Finset.sum_eq_zero fun a _ => ?_
          have hne : s0 ≠ (s0 - k0) + k := fun h => hk (by linear_combination -h)
          rw [if_neg hne, mul_zero]
        · intro hk0; exact (hk0 (Finset.mem_univ _)).elim
      rw [hsingle] at hentry
      obtain ⟨φ, hφ_eq, hφ_alg⟩ := pow_card_iterate_hom F E m
      have hstep := congrArg φ hentry
      rw [map_sum, map_zero] at hstep
      refine hstep.symm.trans ?_ |>.symm
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, hφ_alg]
      congr 1
      rw [hφ_eq, zetaPow_mul_pow ζ hζ.pow_eq_one]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_pow]
      change ((q : ℕ) : ZMod p) ^ m * ((Quotient.out t).1 (i - s0) * a i) = b.1 i * a i
      rw [hb_eq i, mul_assoc]
    have hall_bk : ∀ (b : ZMod p → ZMod p) (k0 : ZMod p),
        ∑ a : ZMod p → ZMod p, algebraMap F E (yF ⟨a, k0⟩) * zetaPow ζ (∑ i : ZMod p, b i * a i) = 0 := by
      intro b k0
      by_cases hconst : ∀ i j : ZMod p, b i = b j
      · have hb : ∀ i : ZMod p, b i = b 0 := fun i => hconst i 0
        have := hall_1k (b 0) k0
        refine this.symm.trans ?_ |>.symm
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 2
        refine Finset.sum_congr rfl fun i _ => by rw [hb i, mul_comm]
      · exact hall_2k ⟨b, hconst⟩ k0
    ext g
    rcases g with ⟨a0, k0⟩
    have hsum_b : ∑ b : ZMod p → ZMod p, zetaPow ζ (-(∑ i : ZMod p, b i * a0 i)) *
        (∑ a : ZMod p → ZMod p, algebraMap F E (yF ⟨a, k0⟩) * zetaPow ζ (∑ i : ZMod p, b i * a i)) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [hall_bk b k0, mul_zero]
    have hswap : ∑ b : ZMod p → ZMod p, zetaPow ζ (-(∑ i : ZMod p, b i * a0 i)) *
        (∑ a : ZMod p → ZMod p, algebraMap F E (yF ⟨a, k0⟩) * zetaPow ζ (∑ i : ZMod p, b i * a i)) =
        ∑ a : ZMod p → ZMod p, algebraMap F E (yF ⟨a, k0⟩) *
          (∑ b : ZMod p → ZMod p, zetaPow ζ (∑ i : ZMod p, b i * (a i - a0 i))) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_left_comm, ← zetaPow_add ζ hζ.pow_eq_one]
      congr 2
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hswap] at hsum_b
    have hsingle_a : ∑ a : ZMod p → ZMod p, algebraMap F E (yF ⟨a, k0⟩) *
        (∑ b : ZMod p → ZMod p, zetaPow ζ (∑ i : ZMod p, b i * (a i - a0 i))) =
        algebraMap F E (yF ⟨a0, k0⟩) * (p : E) ^ p := by
      rw [Finset.sum_eq_single a0]
      · simp only [sub_self, mul_zero, Finset.sum_const_zero, zetaPow_zero, Finset.sum_const,
          Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow]
      · intro a _ ha
        have hdiff : (fun i => a i - a0 i) ≠ 0 := fun h => ha (funext fun i => sub_eq_zero.mp (congrFun h i))
        rw [sum_zetaPow_fun ζ hζ hpE _ , if_neg hdiff, mul_zero]
      · intro ha0; exact (ha0 (Finset.mem_univ _)).elim
    rw [hsingle_a] at hsum_b
    have hpE_pow : (p : E) ^ p ≠ 0 := pow_ne_zero p hpE
    have hcast0 : algebraMap F E (yF ⟨a0, k0⟩) = 0 := (mul_eq_zero.mp hsum_b).resolve_right hpE_pow
    have hy0' : y.coeff ⟨a0, k0⟩ = 0 := (algebraMap F E).injective (by simpa [yF] using hcast0)
    simpa using hy0'
  have hdim_lhs : Module.finrank F (MonoidAlgebra F (WreathCyclic p)) = p ^ (p + 1) := by
    let eFinsupp : MonoidAlgebra F (WreathCyclic p) ≃ₗ[F] (WreathCyclic p →₀ F) :=
      { toFun := MonoidAlgebra.coeff
        invFun := fun f => ⟨f⟩
        left_inv := fun ⟨_⟩ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp }
    let eMA : MonoidAlgebra F (WreathCyclic p) ≃ₗ[F] (WreathCyclic p → F) :=
      eFinsupp.trans (Finsupp.linearEquivFunOnFinite F F (WreathCyclic p))
    rw [eMA.finrank_eq, Module.finrank_pi_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Module.finrank_self, smul_eq_mul, mul_one]
    let eqW : WreathCyclic p ≃ (ZMod p → ZMod p) × ZMod p :=
      ⟨fun x => (x.base, x.top), fun x => ⟨x.1, x.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    rw [Fintype.card_congr eqW, Fintype.card_prod, Fintype.card_fun, ZMod.card, pow_succ]
  have hdim_rhs : Module.finrank F Target = p ^ (p + 1) := by
    dsimp [Target]
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hfinE : Module.finrank F E = d := by
      have hq1 : 1 < q := Fintype.one_lt_card
      have h := Module.card_eq_pow_finrank (K := F) (V := E)
      rw [hcardE] at h
      exact (Nat.pow_right_injective hq1 h).symm
    have hfinM : Module.finrank F (Matrix (ZMod p) (ZMod p) E) = p * p * d := by
      have heq : Matrix (ZMod p) (ZMod p) E ≃ₗ[F] (ZMod p × ZMod p → E) :=
        { toFun := fun M p' => M p'.1 p'.2
          invFun := fun f r c => f (r, c)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [heq.finrank_eq, Module.finrank_pi_fintype]
      simp [Fintype.card_prod, ZMod.card, hfinE, mul_assoc]
    rw [hfinE, hfinM]
    have hS_mul : Fintype.card S * d = p ^ 2 - 1 := by
      have hcs := card_SOrbit q hcop
      rw [Fintype.card_eq_nat_card] at hcs
      have hd_dvd : d ∣ p ^ 2 - 1 := by
        have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (qSubgroup q hcop) (V1 p)
        rw [Finset.sum_eq_single (1 : qSubgroup q hcop)] at hburn
        · have h1 : MulAction.fixedBy (V1 p) (1 : qSubgroup q hcop) = Set.univ := by
            ext v; simp
          rw [Fintype.card_eq_nat_card, h1, Nat.card_eq_fintype_card, Fintype.card_setUniv,
            card_V1, card_qSubgroup] at hburn
          exact ⟨_, hburn.trans (mul_comm _ _)⟩
        · intro g _ hg
          have he : MulAction.fixedBy (V1 p) g = ∅ := by
            ext v; simp only [MulAction.mem_fixedBy, Set.mem_empty_iff_false, iff_false]
            intro hfv; exact hg (smul_V1_free q hcop g v hfv)
          rw [Fintype.card_eq_nat_card, he]; simp
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      change Nat.card S = (p ^ 2 - 1) / d at hcs
      rw [Fintype.card_eq_nat_card, hcs, Nat.div_mul_cancel hd_dvd]
    have hT_mul : Fintype.card T * (p * d) = p ^ p - p := by
      have hct := card_TOrbit q hcop
      rw [Fintype.card_eq_nat_card] at hct
      have hd_dvd : d ∣ p ^ (p - 1) - 1 := by
        let : ∀ g : H2 q hcop, Fintype (MulAction.fixedBy (V2 p) g) := fun _ => Fintype.ofFinite _
        have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (H2 q hcop) (V2 p)
        have hcardH2 : Fintype.card (H2 q hcop) = p * d := by
          rw [Fintype.card_prod]
          have hcardM : Fintype.card (Multiplicative (ZMod p)) = p := by
            let eqM : Multiplicative (ZMod p) ≃ ZMod p :=
              ⟨Multiplicative.toAdd, Multiplicative.ofAdd, fun _ => rfl, fun _ => rfl⟩
            rw [Fintype.card_congr eqM, ZMod.card]
          rw [hcardM, card_qSubgroup]
        rw [Finset.sum_eq_single (1 : H2 q hcop)] at hburn
        · have h1 : MulAction.fixedBy (V2 p) (1 : H2 q hcop) = Set.univ := by
            ext v; simp
          rw [Fintype.card_eq_nat_card, h1, Nat.card_eq_fintype_card, Fintype.card_setUniv,
            card_V2, hcardH2, Fintype.card_eq_nat_card] at hburn
          have hpow_fac : p ^ p - p = p * (p ^ (p - 1) - 1) := by
            have hsub : (p - 1) + 1 = p := Nat.sub_add_cancel hp.out.pos
            rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ', hsub]
          rw [hpow_fac] at hburn
          have hmul : p * (p ^ (p - 1) - 1) = p * (Nat.card (TOrbit q hcop) * d) := by
            rw [hburn]; ring
          have hcancel := Nat.eq_of_mul_eq_mul_left hp.out.pos hmul
          exact ⟨_, hcancel.trans (mul_comm _ _)⟩
        · intro g _ hg
          have he : MulAction.fixedBy (V2 p) g = ∅ := by
            ext v; simp only [MulAction.mem_fixedBy, Set.mem_empty_iff_false, iff_false]
            intro hfv; exact hg (smul_V2_free q hcop g v hfv)
          rw [Fintype.card_eq_nat_card, he]; simp
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      change Nat.card T = (p ^ (p - 1) - 1) / d at hct
      have hpow_fac : p ^ p - p = p * (p ^ (p - 1) - 1) := by
        have hsub : (p - 1) + 1 = p := Nat.sub_add_cancel hp.out.pos
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ', hsub]
      rw [Fintype.card_eq_nat_card, hpow_fac, hct, ← mul_assoc, mul_comm (_ / d) p, mul_assoc, Nat.div_mul_cancel hd_dvd]
    have hcalc : Fintype.card T * (p * p * d) = p * (p ^ p - p) := by
      calc Fintype.card T * (p * p * d) = p * (Fintype.card T * (p * d)) := by ring
        _ = p * (p ^ p - p) := by rw [hT_mul]
    rw [hS_mul, hcalc]
    have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.out.pos
    have hpp : p ≤ p ^ p := Nat.le_self_pow hp.out.pos.ne' p
    zify [hp1, hpp]
    rw [pow_succ']
    ring
  have hbij : Function.Bijective Ψ :=
    ⟨hΨ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Ψ.toLinearMap)
      (hdim_lhs.trans hdim_rhs.symm)).mp hΨ_inj⟩
  let e1 : MonoidAlgebra F (WreathCyclic p) ≃ₐ[F] Target := AlgEquiv.ofBijective Ψ hbij
  let eS : S ≃ Fin ((p ^ 2 - 1) / d) := Fintype.equivFinOfCardEq (card_SOrbit q hcop)
  let eT : T ≃ Fin ((p ^ (p - 1) - 1) / d) := Fintype.equivFinOfCardEq (card_TOrbit q hcop)
  let eP : ZMod p ≃ Fin p := Fintype.equivFinOfCardEq (ZMod.card p)
  let eMat : Matrix (ZMod p) (ZMod p) E ≃ₐ[F] Matrix (Fin p) (Fin p) E :=
    { (Matrix.reindexAlgEquiv E E eP) with
      commutes' := fun c => by
        ext i j
        simp [Matrix.reindexAlgEquiv, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
          Matrix.one_apply, eP.symm.injective.eq_iff] }
  let eSAlg : (S → E) ≃ₐ[F] (Fin ((p ^ 2 - 1) / d) → E) :=
    AlgEquiv.piCongrLeft' F (fun _ => E) eS
  let eTAlg : (T → Matrix (ZMod p) (ZMod p) E) ≃ₐ[F]
      (Fin ((p ^ (p - 1) - 1) / d) → Matrix (Fin p) (Fin p) E) :=
    (AlgEquiv.piCongrRight fun _ => eMat).trans (AlgEquiv.piCongrLeft' F (fun _ => Matrix (Fin p) (Fin p) E) eT)
  let eProd : Target ≃ₐ[F]
      F × (Fin ((p ^ 2 - 1) / d) → E) ×
        (Fin ((p ^ (p - 1) - 1) / d) → Matrix (Fin p) (Fin p) E) :=
    AlgEquiv.prodCongr AlgEquiv.refl (AlgEquiv.prodCongr eSAlg eTAlg)
  exact ⟨E, inferInstance, inferInstance, inferInstance, hcardE, ⟨e1.trans eProd⟩⟩

end MainAlgebra

private theorem solution_proof :
    ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F],
      Nat.Coprime p (Fintype.card F) →
      let d := orderOf ((Fintype.card F : ℕ) : ZMod p)
      ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E),
        Fintype.card E = (Fintype.card F) ^ d ∧
        Nonempty (MonoidAlgebra F (WreathCyclic p) ≃ₐ[F]
          F × (Fin ((p ^ 2 - 1) / d) → E) ×
            (Fin ((p ^ (p - 1) - 1) / d) → Matrix (Fin p) (Fin p) E)) :=
  fun _ _ F _ _ hcop => wedderburn_isom F hcop

end OMA.P_mo_401301

theorem OMA.solution : type_of% @OMA.S_mo_401301.main :=
  OMA.P_mo_401301.solution_proof

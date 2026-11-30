import OMAStatements.S_mo_279824

open OMA.S_mo_279824
open scoped commutatorElement

namespace MO279824Proof

private lemma d4_twoGen : TwoGen (DihedralGroup 4) := by
  refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hr1 : DihedralGroup.r (1 : ZMod 4) ∈ Subgroup.closure
      ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set (DihedralGroup 4)) :=
    Subgroup.subset_closure (by simp)
  have hsr0 : DihedralGroup.sr (0 : ZMod 4) ∈ Subgroup.closure
      ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set (DihedralGroup 4)) :=
    Subgroup.subset_closure (by simp)
  have hr2 : DihedralGroup.r (2 : ZMod 4) ∈ Subgroup.closure
      ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set (DihedralGroup 4)) := by
    have h : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.r 1 = DihedralGroup.r 2 := by decide
    exact h ▸ Subgroup.mul_mem _ hr1 hr1
  have hr3 : DihedralGroup.r (3 : ZMod 4) ∈ Subgroup.closure
      ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set (DihedralGroup 4)) := by
    have h : DihedralGroup.r (2 : ZMod 4) * DihedralGroup.r 1 = DihedralGroup.r 3 := by decide
    exact h ▸ Subgroup.mul_mem _ hr2 hr1
  have hr : ∀ k : ZMod 4, DihedralGroup.r k ∈ Subgroup.closure
      ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set (DihedralGroup 4)) := by
    intro k
    fin_cases k
    · exact Subgroup.one_mem _
    · exact hr1
    · exact hr2
    · exact hr3
  cases x with
  | r k => exact hr k
  | sr k =>
    have h := Subgroup.mul_mem _ hsr0 (hr k)
    simpa [DihedralGroup.sr_mul_r] using h

private lemma d4_r2_center : DihedralGroup.r (2 : ZMod 4) ∈ Subgroup.center (DihedralGroup 4) := by
  rw [Subgroup.mem_center_iff]
  decide

private lemma d4_r2_sq : (DihedralGroup.r (2 : ZMod 4)) ^ 2 = 1 := by
  decide

private lemma d4_r2_pow_odd {m : ℕ} (hm : Odd m) :
    (DihedralGroup.r (2 : ZMod 4)) ^ m = DihedralGroup.r 2 := by
  rcases hm with ⟨k, rfl⟩
  rw [pow_succ, pow_mul, d4_r2_sq, one_pow, one_mul]

private lemma d4_r2_ne_one : (DihedralGroup.r (2 : ZMod 4)) ≠ 1 := by
  decide

private lemma d4_comm_mem_center (x y : DihedralGroup 4) :
    ⁅x, y⁆ ∈ Subgroup.center (DihedralGroup 4) := by
  rw [Subgroup.mem_center_iff]
  revert x y
  decide

private lemma d4_metabelian : Metabelian (DihedralGroup 4) := by
  unfold Metabelian
  have h1 : derivedSeries (DihedralGroup 4) 1 ≤ Subgroup.center (DihedralGroup 4) := by
    change ⁅(⊤ : Subgroup (DihedralGroup 4)), ⊤⁆ ≤ Subgroup.center (DihedralGroup 4)
    rw [Subgroup.commutator_le]
    intro x _ y _
    exact d4_comm_mem_center x y
  rw [eq_bot_iff]
  change ⁅derivedSeries (DihedralGroup 4) 1, derivedSeries (DihedralGroup 4) 1⁆ ≤ ⊥
  rw [Subgroup.commutator_le]
  intro x hx y hy
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  exact ((Subgroup.mem_center_iff.mp (h1 hx)) y).symm

private lemma no_centerless_metabelian_cover
    (P : Type) [Group P] [Finite P]
    (hmeta : Metabelian P) (hZ : Subgroup.center P = ⊥)
    (f : P →* DihedralGroup 4) (hf : Function.Surjective f) : False := by
  classical
  let M : Subgroup P := derivedSeries P 1
  have hM_norm : M.Normal := derivedSeries_normal P 1
  have hM_comm : ∀ a b : M, a * b = b * a := by
    intro a b
    have hcomm : ⁅(a : P), (b : P)⁆ ∈ derivedSeries P 2 :=
      Subgroup.commutator_mem_commutator a.2 b.2
    rw [hmeta, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hcomm
    exact Subtype.ext hcomm
  let _ : CommGroup M := { (inferInstance : Group M) with mul_comm := hM_comm }
  have _ : Subgroup.Normal M := hM_norm
  let Q := P ⧸ M
  have hQ_comm : ∀ a b : Q, a * b = b * a := by
    intro a b
    refine QuotientGroup.induction_on a fun g => QuotientGroup.induction_on b fun h => ?_
    change (QuotientGroup.mk g : Q) * QuotientGroup.mk h = QuotientGroup.mk h * QuotientGroup.mk g
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have hmem : ⁅h⁻¹, g⁻¹⁆ ∈ M := Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have heq : (g * h)⁻¹ * (h * g) = ⁅h⁻¹, g⁻¹⁆ := by
      simp [commutatorElement_def, mul_assoc]
    rwa [heq]
  let _ : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hQ_comm }
  -- Conjugation action of P on M, descending to Q ->* MulAut M
  let conjAut (g : P) : MulAut M :=
    { toFun := fun x => ⟨g * x.1 * g⁻¹, hM_norm.conj_mem x.1 x.2 g⟩
      invFun := fun x => ⟨g⁻¹ * x.1 * g, by simpa using hM_norm.conj_mem x.1 x.2 g⁻¹⟩
      left_inv := fun x => by ext; simp [mul_assoc]
      right_inv := fun x => by ext; simp [mul_assoc]
      map_mul' := fun x y => by ext; simp [mul_assoc] }
  let conjHom : P →* MulAut M :=
    { toFun := conjAut
      map_one' := by ext x; simp [conjAut]
      map_mul' := fun g h => by ext x; simp [conjAut, mul_assoc] }
  have hker : ∀ m ∈ M, conjHom m = 1 := by
    intro m hm
    ext x
    change m * x.1 * m⁻¹ = x.1
    have hc := congr_arg Subtype.val (hM_comm ⟨m, hm⟩ x)
    change m * x.1 = x.1 * m at hc
    rw [hc, mul_inv_cancel_right]
  let act : Q →* MulAut M := QuotientGroup.lift M conjHom hker
  have hact_mk : ∀ (g : P) (x : M), (act (QuotientGroup.mk g) x).1 = g * x.1 * g⁻¹ := fun g x => rfl
  -- Primary subgroups M2 of M, Q2 and Qodd of Q
  let M2 : Subgroup M :=
    { carrier := {x : M | ∃ k : ℕ, x ^ (2 ^ k) = 1}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by
        rintro x y ⟨k, hk⟩ ⟨l, hl⟩
        refine ⟨k + l, ?_⟩
        rw [mul_pow, pow_add, pow_mul, hk, one_pow, one_mul, mul_comm (2 ^ k), pow_mul, hl, one_pow]
      inv_mem' := by
        rintro x ⟨k, hk⟩
        exact ⟨k, by rw [inv_pow, hk, inv_one]⟩ }
  let Q2 : Subgroup Q :=
    { carrier := {q : Q | ∃ k : ℕ, q ^ (2 ^ k) = 1}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by
        rintro x y ⟨k, hk⟩ ⟨l, hl⟩
        refine ⟨k + l, ?_⟩
        rw [mul_pow, pow_add, pow_mul, hk, one_pow, one_mul, mul_comm (2 ^ k), pow_mul, hl, one_pow]
      inv_mem' := by
        rintro x ⟨k, hk⟩
        exact ⟨k, by rw [inv_pow, hk, inv_one]⟩ }
  let Qodd : Subgroup Q :=
    { carrier := {q : Q | ∃ m : ℕ, Odd m ∧ q ^ m = 1}
      one_mem' := ⟨1, odd_one, one_pow 1⟩
      mul_mem' := by
        rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
        refine ⟨m * n, hm.mul hn, ?_⟩
        rw [mul_pow, pow_mul, hx, one_pow, one_mul, mul_comm m n, pow_mul, hy, one_pow]
      inv_mem' := by
        rintro x ⟨m, hm, hx⟩
        exact ⟨m, hm, by rw [inv_pow, hx, inv_one]⟩ }
  -- Every q : Q factors as q2 * q3 with q2 ∈ Q2, q3 ∈ Qodd
  have hQ_split : ∀ q : Q, ∃ q2 ∈ Q2, ∃ q3 ∈ Qodd, q = q2 * q3 := by
    intro q
    have hpos : orderOf q ≠ 0 := (orderOf_pos q).ne'
    obtain ⟨a, b, hb, hab⟩ := Nat.exists_eq_two_pow_mul_odd hpos
    have hcop : Nat.Coprime (2 ^ a) b := by
      refine Nat.Coprime.pow_left a ?_
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      rcases hb with ⟨k, rfl⟩
      omega
    have hbez : (1 : ℤ) = (2 ^ a : ℕ) * Nat.gcdA (2 ^ a) b + (b : ℕ) * Nat.gcdB (2 ^ a) b := by
      have := Nat.gcd_eq_gcd_ab (2 ^ a) b
      rw [hcop.gcd_eq_one] at this
      simpa using this
    let q2 : Q := q ^ ((b : ℤ) * Nat.gcdB (2 ^ a) b)
    let q3 : Q := q ^ (((2 ^ a : ℕ) : ℤ) * Nat.gcdA (2 ^ a) b)
    have hq_pow : q ^ ((2 ^ a * b : ℕ) : ℤ) = 1 := by
      rw [zpow_natCast, ← hab, pow_orderOf_eq_one]
    refine ⟨q2, ?_, q3, ?_, ?_⟩
    · refine ⟨a, ?_⟩
      change (q ^ ((b : ℤ) * Nat.gcdB (2 ^ a) b)) ^ (2 ^ a) = 1
      rw [← zpow_natCast, ← zpow_mul]
      have heq : (b : ℤ) * Nat.gcdB (2 ^ a) b * (2 ^ a : ℕ) = ((2 ^ a * b : ℕ) : ℤ) * Nat.gcdB (2 ^ a) b := by
        push_cast; ring
      rw [heq, zpow_mul, hq_pow, one_zpow]
    · refine ⟨b, hb, ?_⟩
      change (q ^ (((2 ^ a : ℕ) : ℤ) * Nat.gcdA (2 ^ a) b)) ^ b = 1
      rw [← zpow_natCast, ← zpow_mul]
      have heq : ((2 ^ a : ℕ) : ℤ) * Nat.gcdA (2 ^ a) b * (b : ℕ) = ((2 ^ a * b : ℕ) : ℤ) * Nat.gcdA (2 ^ a) b := by
        push_cast; ring
      rw [heq, zpow_mul, hq_pow, one_zpow]
    · dsimp only [q2, q3]
      rw [← zpow_add]
      have heq : (b : ℤ) * Nat.gcdB (2 ^ a) b + ((2 ^ a : ℕ) : ℤ) * Nat.gcdA (2 ^ a) b = 1 := by
        linarith
      rw [heq, zpow_one]
  -- Fintype instances
  let _ : Fintype Qodd := Fintype.ofFinite Qodd
  have hQodd_card : Odd (Fintype.card Qodd) := by
    by_contra h
    rw [Nat.not_odd_iff_even, even_iff_two_dvd] at h
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card 2 h
    obtain ⟨m, hm, hqm⟩ := q.2
    have hq_pow : q ^ m = 1 := Subtype.ext (by simpa using hqm)
    have h2dvd : 2 ∣ m := hq ▸ orderOf_dvd_of_pow_eq_one hq_pow
    rcases hm with ⟨k, rfl⟩
    omega
  -- Lift r 1 and sr 0 to u, v ∈ P, form commutator x0 ∈ M
  obtain ⟨u, hu⟩ := hf (DihedralGroup.r 1)
  obtain ⟨v, hv⟩ := hf (DihedralGroup.sr 0)
  let x0 : M := ⟨⁅u, v⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩
  have hfx0 : f x0.1 = DihedralGroup.r 2 := by
    change f ⁅u, v⁆ = DihedralGroup.r 2
    rw [map_commutatorElement, hu, hv]
    decide
  -- Extract 2-primary part x1 = x0 ^ b ∈ M2
  obtain ⟨a, b, hb, hab⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos x0).ne'
  let x1 : M := x0 ^ b
  have hx1_M2 : x1 ∈ M2 := by
    refine ⟨a, ?_⟩
    change (x0 ^ b) ^ (2 ^ a) = 1
    rw [← pow_mul, mul_comm, ← hab, pow_orderOf_eq_one]
  have hfx1 : f x1.1 = DihedralGroup.r 2 := by
    change f (x0.1 ^ b) = DihedralGroup.r 2
    rw [map_pow, hfx0, d4_r2_pow_odd hb]
  -- Conjugation by any q : Q preserves f-image of x1
  have hfx1_act : ∀ q : Q, f (act q x1).1 = DihedralGroup.r 2 := by
    intro q
    refine QuotientGroup.induction_on q fun g => ?_
    rw [hact_mk, map_mul, map_mul, map_inv, hfx1]
    have hc := Subgroup.mem_center_iff.mp d4_r2_center (f g)
    rw [hc, mul_inv_cancel_right]
  -- Average x1 over Qodd
  let y : M := ∏ q : Qodd, act q.1 x1
  have hy_M2 : y ∈ M2 := by
    refine Subgroup.prod_mem M2 fun q _ => ?_
    obtain ⟨k, hk⟩ := hx1_M2
    exact ⟨k, by rw [← map_pow, hk, map_one]⟩
  have hy_fix : ∀ q : Qodd, act q.1 y = y := by
    intro q
    dsimp only [y]
    rw [map_prod]
    have hmul : ∀ r : Qodd, act q.1 (act r.1 x1) = act (q * r).1 x1 := fun r => by
      change (act q.1 * act r.1) x1 = act (q.1 * r.1) x1
      rw [← map_mul]
    simp_rw [hmul]
    exact Fintype.prod_equiv (Equiv.mulLeft q) _ _ (fun _ => rfl)
  have hfy : f y.1 = DihedralGroup.r 2 := by
    have hprod : ∀ s : Finset Qodd, f (∏ q ∈ s, act q.1 x1).1 = (DihedralGroup.r 2) ^ s.card := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Subgroup.coe_mul, map_mul, hfx1_act, ih,
          Finset.card_insert_of_notMem ha, pow_succ']
    have := hprod Finset.univ
    rw [Finset.card_univ, d4_r2_pow_odd hQodd_card] at this
    exact this
  have hy_ne : y ≠ 1 := by
    intro hy1
    have h1 : f y.1 = 1 := by rw [hy1]; exact map_one f
    exact d4_r2_ne_one (hfy.symm.trans h1)
  -- K = Qodd-fixed points inside M2
  let K : Subgroup M :=
    { carrier := {z : M | z ∈ M2 ∧ ∀ q : Qodd, act q.1 z = z}
      one_mem' := ⟨M2.one_mem, fun q => map_one (act q.1)⟩
      mul_mem' := by
        rintro z w ⟨hz2, hz⟩ ⟨hw2, hw⟩
        exact ⟨M2.mul_mem hz2 hw2, fun q => by rw [map_mul, hz q, hw q]⟩
      inv_mem' := by
        rintro z ⟨hz2, hz⟩
        exact ⟨M2.inv_mem hz2, fun q => by rw [map_inv, hz q]⟩ }
  have hK_pgroup : IsPGroup 2 K := by
    intro z
    obtain ⟨k, hk⟩ := z.2.1
    exact ⟨k, Subtype.ext (by simpa using hk)⟩
  have hK_nontriv : Nontrivial K :=
    ⟨⟨⟨y, hy_M2, hy_fix⟩, 1, fun h => hy_ne (congr_arg Subtype.val h)⟩⟩
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK_card_dvd : 2 ∣ Nat.card K := by
    obtain ⟨n, hn, hcard⟩ := hK_pgroup.nontrivial_iff_card.mp hK_nontriv
    exact hcard.symm ▸ dvd_pow_self 2 hn.ne'
  -- Action of Q2 on K
  have hQ2_pgroup : IsPGroup 2 Q2 := by
    intro q
    obtain ⟨k, hk⟩ := q.2
    exact ⟨k, Subtype.ext (by simpa using hk)⟩
  let _ : MulAction Q2 K :=
    { smul := fun q z => ⟨act q.1 z.1,
        by
          obtain ⟨k, hk⟩ := z.2.1
          exact ⟨k, by rw [← map_pow, hk, map_one]⟩,
        by
          intro r
          have hc : act r.1 (act q.1 z.1) = act q.1 (act r.1 z.1) := by
            change (act r.1 * act q.1) z.1 = (act q.1 * act r.1) z.1
            rw [← map_mul, ← map_mul, mul_comm r.1 q.1]
          rw [hc, z.2.2 r]⟩
      one_smul := fun z => Subtype.ext (by change act 1 z.1 = z.1; simp)
      mul_smul := fun q1 q2 z => Subtype.ext (by
        change act (q1.1 * q2.1) z.1 = act q1.1 (act q2.1 z.1)
        rw [map_mul]; rfl) }
  have hone_fix : (1 : K) ∈ MulAction.fixedPoints Q2 K := by
    intro q
    exact Subtype.ext (map_one (act q.1))
  obtain ⟨z, hz_fix, hz_ne⟩ :=
    hQ2_pgroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point K hK_card_dvd hone_fix
  -- z is fixed by all of Q, hence z.1.1 ∈ center P
  have hz_all : ∀ q : Q, act q z.1 = z.1 := by
    intro q
    obtain ⟨q2, hq2, q3, hq3, rfl⟩ := hQ_split q
    rw [map_mul]
    change act q2 (act q3 z.1) = z.1
    rw [z.2.2 ⟨q3, hq3⟩]
    exact congr_arg Subtype.val (hz_fix ⟨q2, hq2⟩)
  have hz_center : z.1.1 ∈ Subgroup.center P := by
    rw [Subgroup.mem_center_iff]
    intro g
    have h := congr_arg Subtype.val (hz_all (QuotientGroup.mk g))
    rw [hact_mk] at h
    exact mul_inv_eq_iff_eq_mul.mp h
  rw [hZ, Subgroup.mem_bot] at hz_center
  exact hz_ne (Subtype.ext (Subtype.ext hz_center.symm))

end MO279824Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279824.main) := by
  intro h
  obtain ⟨P, _, _, _, hmeta, hZ, f, hf⟩ :=
    h (DihedralGroup 4) MO279824Proof.d4_twoGen MO279824Proof.d4_metabelian
  exact MO279824Proof.no_centerless_metabelian_cover P hmeta hZ f hf

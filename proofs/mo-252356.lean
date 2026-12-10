import OMAStatements.S_mo_252356

namespace OMA.S_mo_252356

open scoped BigOperators

section General

variable {k G A : Type} [Field k] [CommGroup G]
  [CommRing A] [Algebra k A]

private lemma act_mul_apply (α : AlgAction k G A) (g₁ g₂ : G) (a : A) :
    α.act (g₁ * g₂) a = α.act g₁ (α.act g₂ a) := by
  rw [map_mul]
  rfl

private lemma act_one_apply (α : AlgAction k G A) (a : A) :
    α.act 1 a = a := by
  rw [map_one]
  rfl

private def traceH (α : AlgAction k G A) (H : Subgroup G) [Fintype H] (a : A) : A :=
  ∑ h : H, α.act h.1 a

private lemma traceH_mem_inv (α : AlgAction k G A) (H : Subgroup G) [Fintype H] (a : A) :
    traceH α H a ∈ invSubalg α H := by
  intro h hh
  unfold traceH
  rw [map_sum]
  let e : H ≃ H := Equiv.mulLeft ⟨h, hh⟩
  refine Fintype.sum_equiv e _ _ (fun x => ?_)
  show α.act h (α.act x.1 a) = α.act (h * x.1) a
  exact (act_mul_apply α h x.1 a).symm

private lemma traceH_of_inv (α : AlgAction k G A) (H : Subgroup G) [Fintype H]
    (a : invSubalg α H) : traceH α H a.1 = (Fintype.card H : k) • a.1 := by
  unfold traceH
  have hterm : ∀ h : H, α.act h.1 a.1 = a.1 := fun h => a.2 h.1 h.2
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Algebra.smul_def, map_natCast]

private lemma card_H_ne_zero [CharZero k] (H : Subgroup G) [Fintype H] : (Fintype.card H : k) ≠ 0 := by
  have hpos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)

private noncomputable def reynoldsH (α : AlgAction k G A) (H : Subgroup G) [Fintype H] (a : A) :
    invSubalg α H :=
  ⟨(Fintype.card H : k)⁻¹ • traceH α H a,
    (invSubalg α H).smul_mem (traceH_mem_inv α H a) _⟩

private lemma reynoldsH_of_inv [CharZero k] (α : AlgAction k G A) (H : Subgroup G) [Fintype H]
    (a : invSubalg α H) : reynoldsH α H a.1 = a := by
  apply Subtype.ext
  change (Fintype.card H : k)⁻¹ • traceH α H a.1 = a.1
  rw [traceH_of_inv, inv_smul_smul₀ (card_H_ne_zero (k := k) H)]

private lemma reynoldsH_sum {ι : Type*} (α : AlgAction k G A) (H : Subgroup G) [Fintype H]
    (s : Finset ι) (f : ι → A) :
    reynoldsH α H (∑ i ∈ s, f i) = ∑ i ∈ s, reynoldsH α H (f i) := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  change (Fintype.card H : k)⁻¹ • (∑ h : H, α.act h.1 (∑ i ∈ s, f i)) =
    ∑ i ∈ s, (Fintype.card H : k)⁻¹ • (∑ h : H, α.act h.1 (f i))
  simp_rw [map_sum]
  rw [Finset.sum_comm, Finset.smul_sum]

private lemma reynoldsH_mul_inv (α : AlgAction k G A) (H : Subgroup G) [Fintype H]
    (r : A) (a : invSubalg α H) :
    reynoldsH α H (r * a.1) = reynoldsH α H r * a := by
  apply Subtype.ext
  change (Fintype.card H : k)⁻¹ • (∑ h : H, α.act h.1 (r * a.1)) =
    ((Fintype.card H : k)⁻¹ • (∑ h : H, α.act h.1 r)) * a.1
  have hterm : ∀ h : H, α.act h.1 (r * a.1) = α.act h.1 r * a.1 := by
    intro h
    rw [map_mul, a.2 h.1 h.2]
  simp_rw [hterm]
  rw [← Finset.sum_mul, smul_mul_assoc]

private lemma galois_reconstruct (α : AlgAction k G A) (H : Subgroup G) [Fintype H]
    {m : ℕ} {x y : Fin m → A}
    (h1 : (∑ i : Fin m, x i * y i) = 1)
    (h0 : ∀ h : H, h ≠ 1 → (∑ i : Fin m, x i * α.act h.1 (y i)) = 0) (a : A) :
    (∑ i : Fin m, x i * traceH α H (y i * a)) = a := by
  classical
  unfold traceH
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hstep : ∀ h : H, (∑ i : Fin m, x i * α.act h.1 (y i * a)) =
      (∑ i : Fin m, x i * α.act h.1 (y i)) * α.act h.1 a := by
    intro h
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul, mul_assoc]
  simp_rw [hstep]
  rw [Finset.sum_eq_single (1 : H)]
  · have hact1 : ∀ i : Fin m, α.act (1 : H).1 (y i) = y i := fun i => act_one_apply α (y i)
    simp_rw [hact1]
    rw [h1, one_mul]
    exact act_one_apply α a
  · intro h _ hne
    rw [h0 h hne, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ (1 : H)) hmem

private lemma contractIdeal_isQInv (α : AlgAction k G A) (H : Subgroup G)
    (I : Ideal A) (hI : IsGInvIdeal α I) : IsQInvIdeal α H (contractIdeal α H I) := by
  intro q a ha
  induction q using QuotientGroup.induction_on with
  | H g =>
    exact hI g a.1 ha

private lemma extend_contract_eq (α : AlgAction k G A) (H : Subgroup G) [Fintype H]
    (hfree : IsFreeAction α H) (I : Ideal A) (hI : IsGInvIdeal α I) :
    extendIdeal α H (contractIdeal α H I) = I := by
  apply le_antisymm
  · exact Ideal.map_comap_le
  · intro a ha
    obtain ⟨m, x, y, h1, h0⟩ := hfree
    rw [← galois_reconstruct α H h1 h0 a]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    let c : invSubalg α H := ⟨traceH α H (y i * a), traceH_mem_inv α H (y i * a)⟩
    have hc : c ∈ contractIdeal α H I := by
      change traceH α H (y i * a) ∈ I
      unfold traceH
      refine Submodule.sum_mem I (fun h _ => ?_)
      exact hI h.1 (y i * a) (Ideal.mul_mem_left I (y i) ha)
    have hmem : (invSubalg α H).val c ∈ extendIdeal α H (contractIdeal α H I) :=
      Ideal.mem_map_of_mem (invSubalg α H).val.toRingHom hc
    exact Ideal.mul_mem_left _ (x i) hmem

private lemma extendIdeal_isGInv (α : AlgAction k G A) (H : Subgroup G)
    (J : Ideal (invSubalg α H)) (hJ : IsQInvIdeal α H J) :
    IsGInvIdeal α (extendIdeal α H J) := by
  intro g a ha
  have hle : extendIdeal α H J ≤ (extendIdeal α H J).comap (α.act g).toRingHom := by
    rw [extendIdeal, Ideal.map_le_iff_le_comap]
    intro b hb
    change α.act g b.1 ∈ extendIdeal α H J
    have hgb : quotAct α H (QuotientGroup.mk g) b ∈ J := hJ (QuotientGroup.mk g) b hb
    exact Ideal.mem_map_of_mem (invSubalg α H).val.toRingHom hgb
  exact hle ha

private lemma contract_extend_eq [CharZero k] (α : AlgAction k G A) (H : Subgroup G) [Fintype H]
    (J : Ideal (invSubalg α H)) :
    contractIdeal α H (extendIdeal α H J) = J := by
  apply le_antisymm
  · intro a ha
    change a.1 ∈ Ideal.span ((invSubalg α H).val.toRingHom '' (J : Set (invSubalg α H))) at ha
    rw [Submodule.mem_span_set] at ha
    obtain ⟨c, hc, hsum⟩ := ha
    have haeq : a = reynoldsH α H (∑ u ∈ c.support, c u * u) := by
      rw [← reynoldsH_of_inv α H a, ← hsum]
      rfl
    rw [haeq, reynoldsH_sum]
    refine Submodule.sum_mem J (fun u hu => ?_)
    have hu' := hc hu
    rcases hu' with ⟨b, hb, rfl⟩
    change reynoldsH α H (c b.1 * b.1) ∈ J
    rw [reynoldsH_mul_inv]
    exact Ideal.mul_mem_left J _ hb
  · exact Ideal.le_comap_map

private lemma quotInvMap_bijective [CharZero k] (α : AlgAction k G A) (H : Subgroup G) [Fintype H]
    (I : Ideal A) (hI : IsGInvIdeal α I) :
    Function.Bijective (quotInvMap α H I hI) := by
  constructor
  · intro z₁ z₂ hz
    refine Quotient.inductionOn' z₁ (fun a₁ => ?_) hz
    refine Quotient.inductionOn' z₂ (fun a₂ => ?_)
    intro h
    have hval : Ideal.Quotient.mk I a₁.1 = Ideal.Quotient.mk I a₂.1 := congrArg Subtype.val h
    rw [Ideal.Quotient.eq] at hval
    change Ideal.Quotient.mk (contractIdeal α H I) a₁ = Ideal.Quotient.mk (contractIdeal α H I) a₂
    rw [Ideal.Quotient.eq]
    exact hval
  · rintro ⟨z, hz⟩
    refine Quotient.inductionOn' z (fun u => ?_) hz
    intro hu
    refine ⟨Ideal.Quotient.mk (contractIdeal α H I) (reynoldsH α H u), ?_⟩
    apply Subtype.ext
    change Ideal.Quotient.mk I ((Fintype.card H : k)⁻¹ • ∑ h : H, α.act h.1 u) =
      Ideal.Quotient.mk I u
    have hmk_smul : Ideal.Quotient.mk I ((Fintype.card H : k)⁻¹ • ∑ h : H, α.act h.1 u) =
        (Fintype.card H : k)⁻¹ • ∑ h : H, Ideal.Quotient.mk I (α.act h.1 u) := by
      change Ideal.Quotient.mkₐ k I ((Fintype.card H : k)⁻¹ • ∑ h : H, α.act h.1 u) = _
      rw [map_smul, map_sum]
      rfl
    rw [hmk_smul]
    have hterm : ∀ h : H, Ideal.Quotient.mk I (α.act h.1 u) = Ideal.Quotient.mk I u :=
      fun h => hu h
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Algebra.smul_def,
      ← mul_assoc, ← map_natCast (algebraMap k (A ⧸ I)), ← map_mul,
      inv_mul_cancel₀ (card_H_ne_zero (k := k) H), map_one, one_mul]

private lemma isFreeQuotient_of_free (α : AlgAction k G A) (H : Subgroup G) [Fintype H]
    (hfree : IsFreeAction α H) (I : Ideal A) (hI : IsGInvIdeal α I) :
    IsFreeQuotient α H I hI := by
  obtain ⟨m, x, y, h1, h0⟩ := hfree
  refine ⟨m, fun i => Ideal.Quotient.mk I (x i), fun i => Ideal.Quotient.mk I (y i), ?_, ?_, ?_⟩
  · calc
      (∑ i : Fin m, Ideal.Quotient.mk I (x i) * Ideal.Quotient.mk I (y i))
        = Ideal.Quotient.mk I (∑ i : Fin m, x i * y i) := by rw [map_sum]; simp [map_mul]
      _ = 1 := by rw [h1, map_one]
  · intro h hne
    calc
      (∑ i : Fin m, Ideal.Quotient.mk I (x i) * quotRingAct α I hI h.1 (Ideal.Quotient.mk I (y i)))
        = Ideal.Quotient.mk I (∑ i : Fin m, x i * α.act h.1 (y i)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            change Ideal.Quotient.mk I (x i) * Ideal.Quotient.mk I (α.act h.1 (y i)) =
              Ideal.Quotient.mk I (x i * α.act h.1 (y i))
            rw [map_mul]
      _ = 0 := by rw [h0 h hne, map_zero]
  · intro z
    refine Quotient.inductionOn' z (fun u => ?_)
    calc
      (∑ i : Fin m, Ideal.Quotient.mk I (x i) *
          ∑ h : H, quotRingAct α I hI h.1 (Ideal.Quotient.mk I (y i) * Ideal.Quotient.mk I u))
        = Ideal.Quotient.mk I (∑ i : Fin m, x i * traceH α H (y i * u)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [map_mul, traceH, map_sum]
            congr 1
      _ = Ideal.Quotient.mk I u := by rw [galois_reconstruct α H h1 h0 u]

private lemma gCluster_to_qCluster [CharZero k] (α : AlgAction k G A) (H : Subgroup G) [Fintype H]
    (I : Ideal A) (hC : IsGCluster α I) :
    IsQCluster α H (contractIdeal α H I) := by
  obtain ⟨hI, e, he⟩ := hC
  have hJ : IsQInvIdeal α H (contractIdeal α H I) := contractIdeal_isQInv α H I hI
  refine ⟨hJ, ?_⟩
  let toFun : (invSubalg α H ⧸ contractIdeal α H I) → ((G ⧸ H) → k) := fun z q =>
    Quotient.liftOn' q (fun g => e (quotInvMap α H I hI z).1 g) (fun g₁ g₂ hrel => by
      have hmem : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
      have hinv := (quotInvMap α H I hI z).2 ⟨(g₁⁻¹ * g₂)⁻¹, H.inv_mem hmem⟩
      have heq := congrArg (fun w => e w g₁) hinv
      rw [he] at heq
      have harg : ((g₁⁻¹ * g₂)⁻¹)⁻¹ * g₁ = g₂ := by
        rw [inv_inv, mul_comm, mul_inv_cancel_left]
      simpa [regAct, harg] using heq.symm)
  let hbij := quotInvMap_bijective α H I hI
  let invEquiv := Equiv.ofBijective (quotInvMap α H I hI) hbij
  let invFun : ((G ⧸ H) → k) → (invSubalg α H ⧸ contractIdeal α H I) := fun φ =>
    invEquiv.symm ⟨e.symm (fun g => φ (QuotientGroup.mk g)), fun h => by
      apply e.injective
      rw [he, e.apply_symm_apply]
      funext g
      change φ (QuotientGroup.mk (h.1⁻¹ * g)) = φ (QuotientGroup.mk g)
      congr 1
      rw [QuotientGroup.eq]
      have : (h.1⁻¹ * g)⁻¹ * g = h.1 := by
        rw [mul_inv_rev, inv_inv, mul_comm g⁻¹, mul_assoc, inv_mul_cancel, mul_one]
      rw [this]
      exact h.2⟩
  refine ⟨{
    toFun := toFun
    invFun := invFun
    map_add' := fun z₁ z₂ => by
      funext q
      induction q using QuotientGroup.induction_on with
      | H g =>
        refine Quotient.inductionOn' z₁ (fun a₁ => ?_)
        refine Quotient.inductionOn' z₂ (fun a₂ => ?_)
        change e (Ideal.Quotient.mk I (a₁.1 + a₂.1)) g =
          e (Ideal.Quotient.mk I a₁.1) g + e (Ideal.Quotient.mk I a₂.1) g
        rw [map_add, map_add, Pi.add_apply]
    map_smul' := fun c z => by
      funext q
      induction q using QuotientGroup.induction_on with
      | H g =>
        refine Quotient.inductionOn' z (fun a => ?_)
        change e (Ideal.Quotient.mk I (c • a.1)) g = c * e (Ideal.Quotient.mk I a.1) g
        have hmk : Ideal.Quotient.mk I (c • a.1) = c • Ideal.Quotient.mk I a.1 :=
          map_smul (Ideal.Quotient.mkₐ k I) c a.1
        rw [hmk, map_smul, Pi.smul_apply, smul_eq_mul]
    left_inv := fun z => by
      apply hbij.1
      have hsymm := invEquiv.apply_symm_apply
      dsimp only [invFun]
      change invEquiv (invEquiv.symm _) = quotInvMap α H I hI z
      rw [hsymm]
      apply Subtype.ext
      apply e.injective
      rw [e.apply_symm_apply]
      funext g
      rfl
    right_inv := fun φ => by
      funext q
      induction q using QuotientGroup.induction_on with
      | H g =>
        dsimp only [toFun, invFun]
        have hsymm := invEquiv.apply_symm_apply
        change e (invEquiv (invEquiv.symm _)).1 g = φ (QuotientGroup.mk g)
        rw [hsymm, e.apply_symm_apply]
  }, ?_⟩
  intro q z
  induction q using QuotientGroup.induction_on with
  | H g =>
    refine Quotient.inductionOn' z (fun a => ?_)
    funext q'
    induction q' using QuotientGroup.induction_on with
    | H x =>
      change e (Ideal.Quotient.mk I (α.act g a.1)) x =
        e (Ideal.Quotient.mk I a.1) (g⁻¹ * x)
      have hq : Ideal.Quotient.mk I (α.act g a.1) = quotRingAct α I hI g (Ideal.Quotient.mk I a.1) := rfl
      rw [hq, he]
      rfl

end General

section SplitTorsor

variable {k H Q B : Type} [Field k]
  [CommGroup H] [CommGroup Q]
  [CommRing B] [Algebra k B]

private lemma splitTorsor_isFree [Fintype H] (β : AlgAction k Q B) :
    IsFreeAction (splitTorsorAction (H := H) β) (leftSubgroup H Q) := by
  classical
  let eH : Fin (Fintype.card H) ≃ H := (Fintype.equivFin H).symm
  let delta : Fin (Fintype.card H) → (H → B) := fun i h => if h = eH i then 1 else 0
  refine ⟨Fintype.card H, delta, delta, ?_, ?_⟩
  · funext u
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.one_apply, delta]
    rw [Finset.sum_eq_single (eH.symm u)]
    · simp
    · intro i _ hi
      have hne : u ≠ eH i := fun h => hi (by rw [h, eH.symm_apply_apply])
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · intro g hne
    funext u
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hg2 : g.1.2 = 1 := g.2
    have hg1 : g.1.1 ≠ 1 := by
      intro h1
      apply hne
      apply Subtype.ext
      exact Prod.ext h1 hg2
    change delta i u * β.act g.1.2 (delta i (g.1.1⁻¹ * u)) = 0
    rw [hg2, map_one]
    change delta i u * delta i (g.1.1⁻¹ * u) = 0
    dsimp only [delta]
    by_cases hu : u = eH i
    · have hne' : g.1.1⁻¹ * u ≠ eH i := by
        rw [← hu]
        intro heq
        have : g.1.1⁻¹ * u = 1 * u := by rw [one_mul]; exact heq
        have : g.1.1⁻¹ = 1 := mul_right_cancel this
        exact hg1 (inv_eq_one.mp this)
      rw [if_pos hu, if_neg hne', mul_zero]
    · rw [if_neg hu, zero_mul]

private lemma invSubalg_split_const (β : AlgAction k Q B)
    (a : invSubalg (splitTorsorAction (H := H) β) (leftSubgroup H Q)) (h : H) :
    a.1 h = a.1 1 := by
  have hmem : (h⁻¹, (1 : Q)) ∈ leftSubgroup H Q := rfl
  have hact := congrArg (fun f : H → B => f 1) (a.2 (h⁻¹, 1) hmem)
  change β.act 1 (a.1 ((h⁻¹)⁻¹ * 1)) = a.1 1 at hact
  rw [map_one, inv_inv, mul_one] at hact
  exact hact

private def constInv (β : AlgAction k Q B) (b : B) :
    invSubalg (splitTorsorAction (H := H) β) (leftSubgroup H Q) :=
  ⟨fun _ => b, fun g hg => by
    funext h
    change β.act g.2 b = b
    rw [show g.2 = 1 from hg, map_one]
    rfl⟩

private lemma splitTorsor_mem_ideal_iff [Fintype H] (β : AlgAction k Q B)
    (I : Ideal (H → B)) (hI : IsGInvIdeal (splitTorsorAction (H := H) β) I) (f : H → B) :
    f ∈ I ↔ ∀ h : H, constInv β (f h) ∈ contractIdeal (splitTorsorAction (H := H) β) (leftSubgroup H Q) I := by
  classical
  let α := splitTorsorAction (H := H) β
  let LH := leftSubgroup H Q
  let : Fintype LH := Fintype.ofEquiv H
    { toFun := fun h => ⟨(h, 1), rfl⟩
      invFun := fun g => g.1.1
      left_inv := fun _ => rfl
      right_inv := fun g => Subtype.ext (Prod.ext rfl g.2.symm) }
  have hfree : IsFreeAction α LH := splitTorsor_isFree β
  have hext : extendIdeal α LH (contractIdeal α LH I) = I :=
    extend_contract_eq α LH hfree I hI
  constructor
  · intro hf h
    change (fun _ : H => f h) ∈ I
    have hdelta : (fun u : H => if u = h then f h else (0 : B)) ∈ I := by
      have hmul := Ideal.mul_mem_left I (fun u : H => if u = h then (1 : B) else 0) hf
      have heq : (fun u : H => if u = h then (1 : B) else 0) * f =
          fun u : H => if u = h then f h else 0 := by
        funext u
        by_cases hu : u = h <;> simp [hu]
      rwa [heq] at hmul
    have hsum : (fun _ : H => f h) =
        ∑ t : H, α.act (t, (1 : Q)) (fun u : H => if u = h then f h else 0) := by
      funext u
      simp only [Finset.sum_apply]
      rw [Finset.sum_eq_single (u * h⁻¹)]
      · change f h = β.act 1 (if (u * h⁻¹)⁻¹ * u = h then f h else 0)
        rw [map_one]
        have harg : (u * h⁻¹)⁻¹ * u = h := by
          rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
        rw [if_pos harg]
        rfl
      · intro t _ ht
        change β.act 1 (if t⁻¹ * u = h then f h else 0) = 0
        rw [map_one]
        have hne : t⁻¹ * u ≠ h := by
          intro heq
          apply ht
          have : t * (t⁻¹ * u) = t * h := congrArg (t * ·) heq
          rw [mul_inv_cancel_left] at this
          calc
            t = (t * h) * h⁻¹ := by rw [mul_inv_cancel_right]
            _ = u * h⁻¹ := by rw [← this]
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum]
    exact Submodule.sum_mem I (fun t _ => hI (t, 1) _ hdelta)
  · intro hcoord
    rw [← hext]
    have hdecomp : f = ∑ h : H, (fun u : H => if u = h then (1 : B) else 0) * (constInv β (f h)).1 := by
      funext u
      simp only [Finset.sum_apply, Pi.mul_apply, constInv]
      rw [Finset.sum_eq_single u]
      · simp
      · intro h _ hne
        simp [Ne.symm hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hdecomp]
    refine Submodule.sum_mem _ (fun h _ => ?_)
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem (invSubalg α LH).val.toRingHom (hcoord h))

private lemma splitTorsor_qCluster_to_gCluster [Fintype H] (β : AlgAction k Q B)
    (I : Ideal (H → B)) (hI : IsGInvIdeal (splitTorsorAction (H := H) β) I)
    (hQC : IsQCluster (splitTorsorAction (H := H) β) (leftSubgroup H Q)
      (contractIdeal (splitTorsorAction (H := H) β) (leftSubgroup H Q) I)) :
    IsGCluster (splitTorsorAction (H := H) β) I := by
  classical
  let α := splitTorsorAction (H := H) β
  let LH := leftSubgroup H Q
  let J := contractIdeal α LH I
  obtain ⟨hJ, eQ, heQ⟩ := hQC
  refine ⟨hI, ?_⟩
  let toFun : ((H → B) ⧸ I) → ((H × Q) → k) := fun z p =>
    Quotient.liftOn' z
      (fun f => eQ (Ideal.Quotient.mk J (constInv β (f p.1))) (QuotientGroup.mk ((1 : H), p.2)))
      (fun f₁ f₂ hrel => by
        have hdiff : f₁ - f₂ ∈ I := (Submodule.quotientRel_def I).mp hrel
        have hcoord : constInv β ((f₁ - f₂) p.1) ∈ J :=
          (splitTorsor_mem_ideal_iff β I hI (f₁ - f₂)).mp hdiff p.1
        have hmk : Ideal.Quotient.mk J (constInv β (f₁ p.1)) =
            Ideal.Quotient.mk J (constInv β (f₂ p.1)) := by
          rw [Ideal.Quotient.eq]
          exact hcoord
        rw [hmk])
  let invFun : ((H × Q) → k) → ((H → B) ⧸ I) := fun φ =>
    Ideal.Quotient.mk I (fun h =>
      (Quotient.out (eQ.symm (fun q =>
        Quotient.liftOn' q (fun g => φ (h, g.2)) (fun g₁ g₂ hrel => by
          have hmem : g₁⁻¹ * g₂ ∈ LH := QuotientGroup.leftRel_apply.mp hrel
          have h2 : g₁.2⁻¹ * g₂.2 = 1 := hmem
          have heq : g₁.2 = g₂.2 := by
            calc
              g₁.2 = g₁.2 * (g₁.2⁻¹ * g₂.2) := by rw [h2, mul_one]
              _ = g₂.2 := by rw [mul_inv_cancel_left]
          rw [heq])))).1 1)
  refine ⟨{
    toFun := toFun
    invFun := invFun
    map_add' := fun z₁ z₂ => by
      funext p
      refine Quotient.inductionOn' z₁ (fun f₁ => ?_)
      refine Quotient.inductionOn' z₂ (fun f₂ => ?_)
      change eQ (Ideal.Quotient.mk J (constInv β (f₁ p.1 + f₂ p.1))) _ =
        eQ (Ideal.Quotient.mk J (constInv β (f₁ p.1))) _ +
        eQ (Ideal.Quotient.mk J (constInv β (f₂ p.1))) _
      have hconst : constInv (H := H) β (f₁ p.1 + f₂ p.1) = constInv (H := H) β (f₁ p.1) + constInv (H := H) β (f₂ p.1) := by
        apply Subtype.ext; funext _; rfl
      rw [hconst, map_add, map_add, Pi.add_apply]
    map_smul' := fun c z => by
      funext p
      refine Quotient.inductionOn' z (fun f => ?_)
      change eQ (Ideal.Quotient.mk J (constInv β (c • f p.1))) _ =
        c * eQ (Ideal.Quotient.mk J (constInv β (f p.1))) _
      have hconst : constInv (H := H) β (c • f p.1) = c • constInv (H := H) β (f p.1) := by
        apply Subtype.ext; funext _; rfl
      have hmk : Ideal.Quotient.mk J (c • constInv (H := H) β (f p.1)) =
          c • Ideal.Quotient.mk J (constInv (H := H) β (f p.1)) :=
        map_smul (Ideal.Quotient.mkₐ k J) c (constInv (H := H) β (f p.1))
      rw [hconst, hmk, map_smul, Pi.smul_apply, smul_eq_mul]
    left_inv := fun z => by
      refine Quotient.inductionOn' z (fun f => ?_)
      change Ideal.Quotient.mk I _ = Ideal.Quotient.mk I f
      rw [Ideal.Quotient.eq, splitTorsor_mem_ideal_iff β I hI]
      intro h
      let ψ : ((H × Q) ⧸ LH) → k := fun q =>
        Quotient.liftOn' q (fun g => eQ (Ideal.Quotient.mk J (constInv β (f h))) (QuotientGroup.mk (1, g.2)))
          (fun g₁ g₂ hrel => by
            have hmem : g₁⁻¹ * g₂ ∈ LH := QuotientGroup.leftRel_apply.mp hrel
            have h2 : g₁.2⁻¹ * g₂.2 = 1 := hmem
            have heq : g₁.2 = g₂.2 := by
              calc
                g₁.2 = g₁.2 * (g₁.2⁻¹ * g₂.2) := by rw [h2, mul_one]
                _ = g₂.2 := by rw [mul_inv_cancel_left]
            rw [heq])
      have hψ : ψ = eQ (Ideal.Quotient.mk J (constInv β (f h))) := by
        funext q
        induction q using QuotientGroup.induction_on with
        | H g =>
          change eQ (Ideal.Quotient.mk J (constInv β (f h))) (QuotientGroup.mk (1, g.2)) =
            eQ (Ideal.Quotient.mk J (constInv β (f h))) (QuotientGroup.mk g)
          have hqeq : (QuotientGroup.mk ((1 : H), g.2) : (H × Q) ⧸ LH) = QuotientGroup.mk g := by
            rw [QuotientGroup.eq]
            exact inv_mul_cancel g.2
          rw [hqeq]
      have hout : Ideal.Quotient.mk J (Quotient.out (eQ.symm ψ)) = Ideal.Quotient.mk J (constInv β (f h)) := by
        have h1 : Ideal.Quotient.mk J (Quotient.out (eQ.symm ψ)) = eQ.symm ψ := Quotient.out_eq (eQ.symm ψ)
        rw [h1, hψ, eQ.symm_apply_apply]
      have hconst_out : constInv β ((Quotient.out (eQ.symm ψ)).1 1) = Quotient.out (eQ.symm ψ) := by
        apply Subtype.ext
        funext u
        exact (invSubalg_split_const β _ u).symm
      have hsub : constInv β ((Quotient.out (eQ.symm ψ)).1 1 - f h) =
          Quotient.out (eQ.symm ψ) - constInv β (f h) := by
        rw [← hconst_out]
        apply Subtype.ext
        funext u
        rfl
      change constInv β ((Quotient.out (eQ.symm ψ)).1 1 - f h) ∈ J
      rw [hsub]
      exact Ideal.Quotient.eq.mp hout
    right_inv := fun φ => by
      funext p
      dsimp only [toFun, invFun]
      let ψ : ((H × Q) ⧸ LH) → k := fun q =>
        Quotient.liftOn' q (fun g => φ (p.1, g.2)) (fun g₁ g₂ hrel => by
          have hmem : g₁⁻¹ * g₂ ∈ LH := QuotientGroup.leftRel_apply.mp hrel
          have h2 : g₁.2⁻¹ * g₂.2 = 1 := hmem
          have heq : g₁.2 = g₂.2 := by
            calc
              g₁.2 = g₁.2 * (g₁.2⁻¹ * g₂.2) := by rw [h2, mul_one]
              _ = g₂.2 := by rw [mul_inv_cancel_left]
          rw [heq])
      have hconst_out : constInv β ((Quotient.out (eQ.symm ψ)).1 1) = Quotient.out (eQ.symm ψ) := by
        apply Subtype.ext
        funext u
        exact (invSubalg_split_const β _ u).symm
      change eQ (Ideal.Quotient.mk J (constInv β ((Quotient.out (eQ.symm ψ)).1 1)))
        (QuotientGroup.mk (1, p.2)) = φ p
      have h1 : Ideal.Quotient.mk J (Quotient.out (eQ.symm ψ)) = eQ.symm ψ := Quotient.out_eq (eQ.symm ψ)
      rw [hconst_out, h1, eQ.apply_symm_apply]
      rfl
  }, ?_⟩
  intro g z
  refine Quotient.inductionOn' z (fun f => ?_)
  funext p
  change eQ (Ideal.Quotient.mk J (constInv β (β.act g.2 (f (g.1⁻¹ * p.1)))))
      (QuotientGroup.mk (1, p.2)) =
    eQ (Ideal.Quotient.mk J (constInv β (f (g.1⁻¹ * p.1))))
      (QuotientGroup.mk (1, g.2⁻¹ * p.2))
  have hact : Ideal.Quotient.mk J (constInv β (β.act g.2 (f (g.1⁻¹ * p.1)))) =
      quotSubAct α LH J hJ (QuotientGroup.mk (1, g.2))
        (Ideal.Quotient.mk J (constInv β (f (g.1⁻¹ * p.1)))) := by
    change Ideal.Quotient.mk J (constInv β (β.act g.2 (f (g.1⁻¹ * p.1)))) =
      Ideal.Quotient.mk J (quotAct α LH (QuotientGroup.mk (1, g.2)) (constInv β (f (g.1⁻¹ * p.1))))
    congr 1
  rw [hact, heQ]
  change eQ (Ideal.Quotient.mk J (constInv β (f (g.1⁻¹ * p.1))))
      ((QuotientGroup.mk ((1 : H), g.2))⁻¹ * QuotientGroup.mk (1, p.2)) = _
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
  have hpair : ((1 : H), g.2)⁻¹ * ((1 : H), p.2) = ((1 : H), g.2⁻¹ * p.2) := by
    ext <;> simp
  rw [hpair]

end SplitTorsor

end OMA.S_mo_252356

open OMA.S_mo_252356 in
theorem OMA.solution : type_of% @OMA.S_mo_252356.main := by
  refine ⟨?_, ?_⟩
  · intro k _ _ G _ _ A _ _ α H _ hfree
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro I hI
      exact ⟨contractIdeal_isQInv α H I hI, extend_contract_eq α H hfree I hI⟩
    · intro J hJ
      exact ⟨extendIdeal_isGInv α H J hJ, contract_extend_eq α H J⟩
    · intro I hI
      exact ⟨quotInvMap_bijective α H I hI, isFreeQuotient_of_free α H hfree I hI⟩
    · intro I hC
      exact gCluster_to_qCluster α H I hC
  · intro k _ _ H Q _ _ _ _ B _ _ β
    classical
    refine ⟨splitTorsor_isFree β, ?_⟩
    intro I hI
    exact ⟨fun hC => gCluster_to_qCluster _ _ I hC,
      fun hQC => splitTorsor_qCluster_to_gCluster β I hI hQC⟩

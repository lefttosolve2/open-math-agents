import OMAStatements.S_mo_492698

open Set

private lemma mem_V_ne_zero {p : OMA.S_mo_492698.V} :
    p.1.2.1 ≠ 0 ∧ p.1.2.2 ≠ 0 := by
  have hp : p.1.1 * p.1.2.1 * p.1.2.2 = 1 := sub_eq_zero.mp p.2
  constructor
  · intro h0; rw [h0, mul_zero, zero_mul] at hp; exact zero_ne_one hp
  · intro h0; rw [h0, mul_zero] at hp; exact zero_ne_one hp

private noncomputable def signPair (p : OMA.S_mo_492698.V) : Bool × Bool :=
  (decide (0 < p.1.2.1), decide (0 < p.1.2.2))

private lemma continuous_signPair : Continuous signPair := by
  rw [continuous_def]
  intro s _
  have hunion : signPair ⁻¹' s = ⋃ b ∈ s, signPair ⁻¹' {b} := by
    ext x; simp
  rw [hunion]
  refine isOpen_biUnion fun ⟨b1, b2⟩ _ => ?_
  have heq : signPair ⁻¹' {(b1, b2)} =
      {p : OMA.S_mo_492698.V |
        (if b1 then 0 < p.1.2.1 else p.1.2.1 < 0) ∧
        (if b2 then 0 < p.1.2.2 else p.1.2.2 < 0)} := by
    ext p
    have ⟨hy, hz⟩ := mem_V_ne_zero (p := p)
    simp only [Set.mem_preimage, Set.mem_singleton_iff, signPair, Prod.mk.injEq]
    change (decide (0 < p.1.2.1) = b1 ∧ decide (0 < p.1.2.2) = b2) ↔
      ((if b1 = true then 0 < p.1.2.1 else p.1.2.1 < 0) ∧
       (if b2 = true then 0 < p.1.2.2 else p.1.2.2 < 0))
    cases b1 <;> cases b2 <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt,
      Bool.false_eq_true, ↓reduceIte]
    · exact ⟨fun ⟨h1, h2⟩ => ⟨lt_of_le_of_ne h1 hy, lt_of_le_of_ne h2 hz⟩,
        fun ⟨h1, h2⟩ => ⟨h1.le, h2.le⟩⟩
    · exact ⟨fun ⟨h1, h2⟩ => ⟨lt_of_le_of_ne h1 hy, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.le, h2⟩⟩
    · exact ⟨fun ⟨h1, h2⟩ => ⟨h1, lt_of_le_of_ne h2 hz⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.le⟩⟩
  rw [heq]
  have h1 : IsOpen {p : OMA.S_mo_492698.V | if b1 then 0 < p.1.2.1 else p.1.2.1 < 0} := by
    cases b1
    · exact (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).preimage
        continuous_subtype_val
    · exact (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).preimage
        continuous_subtype_val
  have h2 : IsOpen {p : OMA.S_mo_492698.V | if b2 then 0 < p.1.2.2 else p.1.2.2 < 0} := by
    cases b2
    · exact (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const).preimage
        continuous_subtype_val
    · exact (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).preimage
        continuous_subtype_val
  exact h1.inter h2

private def basePt (b : Bool × Bool) : OMA.S_mo_492698.V :=
  let s1 : ℝ := if b.1 then 1 else -1
  let s2 : ℝ := if b.2 then 1 else -1
  ⟨(s1 * s2, s1, s2), by
    change (s1 * s2) * s1 * s2 - 1 = 0
    cases hb1 : b.1 <;> cases hb2 : b.2 <;> simp [s1, s2, hb1, hb2]⟩

private lemma signPair_basePt (b : Bool × Bool) : signPair (basePt b) = b := by
  rcases b with ⟨b1, b2⟩
  cases b1 <;> cases b2 <;> simp [signPair, basePt]

private lemma mk_eq_basePt (p : OMA.S_mo_492698.V) :
    ConnectedComponents.mk p = ConnectedComponents.mk (basePt (signPair p)) := by
  let b := signPair p
  let s1 : ℝ := if b.1 then 1 else -1
  let s2 : ℝ := if b.2 then 1 else -1
  let y : ℝ → ℝ := fun t => (1 - t) * p.1.2.1 + t * s1
  let z : ℝ → ℝ := fun t => (1 - t) * p.1.2.2 + t * s2
  have ⟨hy_ne, hz_ne⟩ := mem_V_ne_zero (p := p)
  have hy_nz : ∀ t ∈ Icc (0 : ℝ) 1, y t ≠ 0 := by
    intro t ht
    cases hb1 : b.1
    · have hp_neg : p.1.2.1 < 0 := by
        have : decide (0 < p.1.2.1) = false := hb1
        rw [decide_eq_false_iff_not] at this
        exact lt_of_le_of_ne (not_lt.mp this) hy_ne
      have hs1 : s1 = -1 := by simp [s1, hb1]
      have h1t : 0 ≤ 1 - t := by linarith [ht.2]
      dsimp only [y]; rw [hs1]
      intro h0
      by_cases ht0 : t = 0
      · subst ht0; linarith
      · have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hm : 0 ≤ (1 - t) * (-p.1.2.1) := mul_nonneg h1t (neg_nonneg.mpr hp_neg.le)
        linarith
    · have hp_pos : 0 < p.1.2.1 := by
        have : decide (0 < p.1.2.1) = true := hb1
        rwa [decide_eq_true_eq] at this
      have hs1 : s1 = 1 := by simp [s1, hb1]
      have h1t : 0 ≤ 1 - t := by linarith [ht.2]
      dsimp only [y]; rw [hs1]
      intro h0
      by_cases ht0 : t = 0
      · subst ht0; linarith
      · have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hm : 0 ≤ (1 - t) * p.1.2.1 := mul_nonneg h1t hp_pos.le
        linarith
  have hz_nz : ∀ t ∈ Icc (0 : ℝ) 1, z t ≠ 0 := by
    intro t ht
    cases hb2 : b.2
    · have hp_neg : p.1.2.2 < 0 := by
        have : decide (0 < p.1.2.2) = false := hb2
        rw [decide_eq_false_iff_not] at this
        exact lt_of_le_of_ne (not_lt.mp this) hz_ne
      have hs2 : s2 = -1 := by simp [s2, hb2]
      have h1t : 0 ≤ 1 - t := by linarith [ht.2]
      dsimp only [z]; rw [hs2]
      intro h0
      by_cases ht0 : t = 0
      · subst ht0; linarith
      · have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hm : 0 ≤ (1 - t) * (-p.1.2.2) := mul_nonneg h1t (neg_nonneg.mpr hp_neg.le)
        linarith
    · have hp_pos : 0 < p.1.2.2 := by
        have : decide (0 < p.1.2.2) = true := hb2
        rwa [decide_eq_true_eq] at this
      have hs2 : s2 = 1 := by simp [s2, hb2]
      have h1t : 0 ≤ 1 - t := by linarith [ht.2]
      dsimp only [z]; rw [hs2]
      intro h0
      by_cases ht0 : t = 0
      · subst ht0; linarith
      · have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hm : 0 ≤ (1 - t) * p.1.2.2 := mul_nonneg h1t hp_pos.le
        linarith
  let γ : Icc (0 : ℝ) 1 → OMA.S_mo_492698.V := fun t =>
    ⟨(1 / (y t.1 * z t.1), y t.1, z t.1), by
      change (1 / (y t.1 * z t.1)) * y t.1 * z t.1 - 1 = 0
      have hmul : y t.1 * z t.1 ≠ 0 := mul_ne_zero (hy_nz t.1 t.2) (hz_nz t.1 t.2)
      rw [mul_assoc, one_div_mul_cancel hmul, sub_self]⟩
  have hcont_y : Continuous (fun t : Icc (0 : ℝ) 1 => y t.1) :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have hcont_z : Continuous (fun t : Icc (0 : ℝ) 1 => z t.1) :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have hcont_γ : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    refine (Continuous.div continuous_const (hcont_y.mul hcont_z) ?_).prodMk
      (hcont_y.prodMk hcont_z)
    intro t
    exact mul_ne_zero (hy_nz t.1 t.2) (hz_nz t.1 t.2)
  have hp_eq : γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p := by
    apply Subtype.ext
    have hy0 : y 0 = p.1.2.1 := by simp [y]
    have hz0 : z 0 = p.1.2.2 := by simp [z]
    have hp_eq1 : p.1.1 * p.1.2.1 * p.1.2.2 = 1 := sub_eq_zero.mp p.2
    have hx0 : 1 / (y 0 * z 0) = p.1.1 := by
      rw [hy0, hz0, div_eq_iff (mul_ne_zero hy_ne hz_ne)]
      linarith [hp_eq1]
    ext
    · change 1 / (y 0 * z 0) = p.1.1; exact hx0
    · change y 0 = p.1.2.1; exact hy0
    · change z 0 = p.1.2.2; exact hz0
  have hbase_eq : γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = basePt b := by
    apply Subtype.ext
    have hy1 : y 1 = s1 := by simp [y]
    have hz1 : z 1 = s2 := by simp [z]
    have hx1 : 1 / (y 1 * z 1) = s1 * s2 := by
      rw [hy1, hz1]
      cases hb1 : b.1 <;> cases hb2 : b.2 <;> simp [s1, s2, hb1, hb2]
    ext
    · change 1 / (y 1 * z 1) = (basePt b).1.1; exact hx1
    · change y 1 = (basePt b).1.2.1; exact hy1
    · change z 1 = (basePt b).1.2.2; exact hz1
  have hpre : IsPreconnected (γ '' univ) := by
    haveI : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    exact isPreconnected_univ.image γ hcont_γ.continuousOn
  have hp_mem : p ∈ γ '' univ := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, mem_univ _, hp_eq⟩
  have hbase_mem : basePt b ∈ γ '' univ := ⟨⟨1, right_mem_Icc.mpr zero_le_one⟩, mem_univ _, hbase_eq⟩
  have hsub := hpre.subset_connectedComponent hp_mem
  exact ConnectedComponents.coe_eq_coe.mpr (by simpa [b] using connectedComponent_eq (hsub hbase_mem))

theorem OMA.solution : type_of% @OMA.S_mo_492698.main := by
  let toFun : ConnectedComponents OMA.S_mo_492698.V → Bool × Bool :=
    Continuous.connectedComponentsLift continuous_signPair
  let invFun : Bool × Bool → ConnectedComponents OMA.S_mo_492698.V :=
    fun b => ConnectedComponents.mk (basePt b)
  let e : ConnectedComponents OMA.S_mo_492698.V ≃ Bool × Bool :=
    { toFun := toFun
      invFun := invFun
      left_inv := by
        intro c
        obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
        change ConnectedComponents.mk (basePt (toFun (ConnectedComponents.mk p))) =
          ConnectedComponents.mk p
        have hlift : toFun (ConnectedComponents.mk p) = signPair p := rfl
        rw [hlift, ← mk_eq_basePt p]
      right_inv := by
        intro b
        change toFun (ConnectedComponents.mk (basePt b)) = b
        have hlift : toFun (ConnectedComponents.mk (basePt b)) = signPair (basePt b) := rfl
        rw [hlift, signPair_basePt] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

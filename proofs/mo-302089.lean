import OMAStatements.S_mo_302089

namespace OMA.P_mo_302089

open OMA.S_mo_302089

private lemma fps4Mul_monom_left (a b c d : ℕ) (g : FPS4) (p : ℕ × ℕ × ℕ × ℕ) :
    fps4Mul (fps4Monom a b c d) g p =
      if a ≤ p.1 ∧ b ≤ p.2.1 ∧ c ≤ p.2.2.1 ∧ d ≤ p.2.2.2 then
        g (p.1 - a, p.2.1 - b, p.2.2.1 - c, p.2.2.2 - d)
      else 0 := by
  unfold fps4Mul fps4Monom
  by_cases h : a ≤ p.1 ∧ b ≤ p.2.1 ∧ c ≤ p.2.2.1 ∧ d ≤ p.2.2.2
  · rw [if_pos h]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single d]
          · simp
          · intro l _ hl
            simp [hl]
          · intro hd
            exfalso
            apply hd
            rw [Finset.mem_range]
            omega
        · intro k _ hk
          refine Finset.sum_eq_zero (fun l _ => ?_)
          simp [hk]
        · intro hc
          exfalso
          apply hc
          rw [Finset.mem_range]
          omega
      · intro j _ hj
        refine Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun l _ => ?_))
        simp [hj]
      · intro hb
        exfalso
        apply hb
        rw [Finset.mem_range]
        omega
    · intro i _ hi
      refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun k _ =>
        Finset.sum_eq_zero (fun l _ => ?_)))
      simp [hi]
    · intro ha
      exfalso
      apply ha
      rw [Finset.mem_range]
      omega
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j hj =>
      Finset.sum_eq_zero (fun k hk => Finset.sum_eq_zero (fun l hl => ?_))))
    rw [Finset.mem_range] at hi hj hk hl
    have hne : ¬ (i = a ∧ j = b ∧ k = c ∧ l = d) := by omega
    simp [hne]

private lemma fps4Mul_monom_monom (a b c d a' b' c' d' : ℕ) :
    fps4Mul (fps4Monom a b c d) (fps4Monom a' b' c' d') =
      fps4Monom (a + a') (b + b') (c + c') (d + d') := by
  funext ⟨i, j, k, l⟩
  rw [fps4Mul_monom_left]
  unfold fps4Monom
  by_cases h1 : a ≤ i ∧ b ≤ j ∧ c ≤ k ∧ d ≤ l
  · rw [if_pos h1]
    by_cases h2 : i - a = a' ∧ j - b = b' ∧ k - c = c' ∧ l - d = d'
    · have h3 : i = a + a' ∧ j = b + b' ∧ k = c + c' ∧ l = d + d' := by omega
      simp [h3]
    · have h3 : ¬ (i = a + a' ∧ j = b + b' ∧ k = c + c' ∧ l = d + d') := by omega
      simp [h2, h3]
  · rw [if_neg h1]
    have h3 : ¬ (i = a + a' ∧ j = b + b' ∧ k = c + c' ∧ l = d + d') := by omega
    simp [h3]

private lemma fps4Mul_at_m0m0 (m : ℕ) {g u : FPS4} (hg : InSymbPower m g) :
    fps4Mul g u (m, 0, m, 0) = g (m, 0, m, 0) * u (0, 0, 0, 0) := by
  unfold fps4Mul
  rw [Finset.sum_eq_single m]
  · simp only [Nat.zero_add, Nat.sub_self, Finset.range_one, Finset.sum_singleton]
    rw [Finset.sum_eq_single m]
    · simp
    · intro k hk hkm
      rw [Finset.mem_range] at hk
      have hne : m + 0 ≠ k + 0 := by omega
      rw [hg.1 m 0 k 0 hne, Rat.zero_mul]
    · intro hm
      exfalso
      apply hm
      rw [Finset.mem_range]
      omega
  · intro i hi him
    rw [Finset.mem_range] at hi
    refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun k _ =>
      Finset.sum_eq_zero (fun l _ => ?_)))
    rw [hg.2 i j k l (by omega), Rat.zero_mul]
  · intro hm
    exfalso
    apply hm
    rw [Finset.mem_range]
    omega

private lemma fps4Mul_at_m00m (m : ℕ) {g u : FPS4} (hg : InSymbPower m g) :
    fps4Mul g u (m, 0, 0, m) = g (m, 0, 0, m) * u (0, 0, 0, 0) := by
  unfold fps4Mul
  rw [Finset.sum_eq_single m]
  · simp only [Nat.zero_add, Nat.sub_self, Finset.range_one, Finset.sum_singleton]
    rw [Finset.sum_eq_single m]
    · simp
    · intro l hl hlm
      rw [Finset.mem_range] at hl
      have hne : m + 0 ≠ 0 + l := by omega
      rw [hg.1 m 0 0 l hne, Rat.zero_mul]
    · intro hm
      exfalso
      apply hm
      rw [Finset.mem_range]
      omega
  · intro i hi him
    rw [Finset.mem_range] at hi
    refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun k _ =>
      Finset.sum_eq_zero (fun l _ => ?_)))
    rw [hg.2 i j k l (by omega), Rat.zero_mul]
  · intro hm
    exfalso
    apply hm
    rw [Finset.mem_range]
    omega

private lemma rat_mul_eq_zero_iff (a b : ℚ) (h : a * b = 0) (ha : a ≠ 0) : b = 0 := by
  have h1 : a⁻¹ * (a * b) = 0 := by
    rw [h, Rat.mul_zero]
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul] at h1
  exact h1

lemma part1_segre_non_qcartier :
    InSegreRing segreX ∧ InSegreRing segreY ∧ InSegreRing segreZ ∧ InSegreRing segreW ∧
    fps4Mul segreX segreY = fps4Mul segreZ segreW ∧
    (∀ f g : FPS4, InSegreRing f → InSegreRing g → InSegreRing (fps4Mul f g)) ∧
    (∀ m : ℕ, 1 ≤ m →
      InSymbPower m (fps4Monom m 0 m 0) ∧
      InSymbPower m (fps4Monom m 0 0 m) ∧
      ¬ ∃ g u v : FPS4, InSymbPower m g ∧ InSegreRing u ∧ InSegreRing v ∧
        fps4Mul g u = fps4Monom m 0 m 0 ∧ fps4Mul g v = fps4Monom m 0 0 m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k l hne
    unfold segreX fps4Monom
    have h : ¬ (i = 1 ∧ j = 0 ∧ k = 1 ∧ l = 0) := by omega
    simp [h]
  · intro i j k l hne
    unfold segreY fps4Monom
    have h : ¬ (i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 1) := by omega
    simp [h]
  · intro i j k l hne
    unfold segreZ fps4Monom
    have h : ¬ (i = 1 ∧ j = 0 ∧ k = 0 ∧ l = 1) := by omega
    simp [h]
  · intro i j k l hne
    unfold segreW fps4Monom
    have h : ¬ (i = 0 ∧ j = 1 ∧ k = 1 ∧ l = 0) := by omega
    simp [h]
  · unfold segreX segreY segreZ segreW
    rw [fps4Mul_monom_monom, fps4Mul_monom_monom]
  · intro f g hf hg i j k l hne
    unfold fps4Mul
    refine Finset.sum_eq_zero (fun a ha => Finset.sum_eq_zero (fun b hb =>
      Finset.sum_eq_zero (fun c hc => Finset.sum_eq_zero (fun d hd => ?_))))
    rw [Finset.mem_range] at ha hb hc hd
    dsimp only at ha hb hc hd
    by_cases h1 : a + b = c + d
    · have h2 : (i - a) + (j - b) ≠ (k - c) + (l - d) := by omega
      rw [hg (i - a) (j - b) (k - c) (l - d) h2, Rat.mul_zero]
    · rw [hf a b c d h1, Rat.zero_mul]
  · intro m hm
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro i j k l hne
      unfold fps4Monom
      have h : ¬ (i = m ∧ j = 0 ∧ k = m ∧ l = 0) := by omega
      simp [h]
    · intro i j k l hlt
      unfold fps4Monom
      have h : ¬ (i = m ∧ j = 0 ∧ k = m ∧ l = 0) := by omega
      simp [h]
    · intro i j k l hne
      unfold fps4Monom
      have h : ¬ (i = m ∧ j = 0 ∧ k = 0 ∧ l = m) := by omega
      simp [h]
    · intro i j k l hlt
      unfold fps4Monom
      have h : ¬ (i = m ∧ j = 0 ∧ k = 0 ∧ l = m) := by omega
      simp [h]
    · rintro ⟨g, u, v, hg, _, _, hgu, hgv⟩
      have h1 : g (m, 0, m, 0) * u (0, 0, 0, 0) = 1 := by
        have hc := congrArg (fun f : FPS4 => f (m, 0, m, 0)) hgu
        rw [fps4Mul_at_m0m0 m hg] at hc
        simpa [fps4Monom] using hc
      have h2 : g (m, 0, 0, m) * v (0, 0, 0, 0) = 1 := by
        have hc := congrArg (fun f : FPS4 => f (m, 0, 0, m)) hgv
        rw [fps4Mul_at_m00m m hg] at hc
        simpa [fps4Monom] using hc
      have h3 : g (m, 0, 0, m) * u (0, 0, 0, 0) = 0 := by
        have hc := congrArg (fun f : FPS4 => f (m, 0, 0, m)) hgu
        rw [fps4Mul_at_m00m m hg] at hc
        have hne : ¬ (0 = m ∧ m = 0) := by omega
        simpa [fps4Monom, hne] using hc
      have hg_ne : g (m, 0, 0, m) ≠ 0 := by
        intro hz
        rw [hz, Rat.zero_mul] at h2
        exact absurd h2 (by decide)
      have hu_eq : u (0, 0, 0, 0) = 0 := rat_mul_eq_zero_iff _ _ h3 hg_ne
      rw [hu_eq, Rat.mul_zero] at h1
      exact absurd h1 (by decide)

private lemma rat_eq_div_of_mul_eq {a b c : ℚ} (ha : a ≠ 0) (h : b = a * c) : c = b * a⁻¹ := by
  rw [h, Rat.mul_comm a c, Rat.mul_assoc, Rat.mul_inv_cancel a ha, Rat.mul_one]

private lemma atiyahXMinus_ext {q1 q2 : AtiyahXMinus} (hp : q1.pt = q2.pt)
    (hs : q1.slope = q2.slope) : q1 = q2 := by
  cases q1
  cases q2
  simp only at hp hs
  subst hp hs
  rfl

private lemma atiyahXPlus_ext {q1 q2 : AtiyahXPlus} (hp : q1.pt = q2.pt)
    (hs : q1.slope = q2.slope) : q1 = q2 := by
  cases q1
  cases q2
  simp only at hp hs
  subst hp hs
  rfl

private lemma blowupOrigin_ext {q1 q2 : BlowupOrigin} (hp : q1.pt = q2.pt)
    (hm : q1.sMinus = q2.sMinus) (hpl : q1.sPlus = q2.sPlus) : q1 = q2 := by
  cases q1
  cases q2
  simp only at hp hm hpl
  subst hp hm hpl
  rfl

private lemma existsUnique_atiyahXMinus_ne (p : QuadricCone) (hp : p ≠ coneOrigin) :
    ∃! q : AtiyahXMinus, fMinus q = p := by
  by_cases hx : p.x ≠ 0
  · refine ⟨⟨p, .finite (p.z * p.x⁻¹), ?_⟩, rfl, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [Rat.mul_comm p.z p.x⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel p.x hx, Rat.one_mul]
      · have hc := p.eq_cone
        have h1 : p.x * (p.w * (p.z * p.x⁻¹)) = p.x * p.y := by
          calc p.x * (p.w * (p.z * p.x⁻¹))
              = (p.x * p.x⁻¹) * (p.z * p.w) := by
                rw [Rat.mul_comm p.z p.x⁻¹, ← Rat.mul_assoc p.w, Rat.mul_comm p.w p.x⁻¹,
                  ← Rat.mul_assoc p.x, ← Rat.mul_assoc p.x, Rat.mul_assoc (p.x * p.x⁻¹), Rat.mul_comm p.w p.z]
            _ = p.z * p.w := by rw [Rat.mul_inv_cancel p.x hx, Rat.one_mul]
            _ = p.x * p.y := hc.symm
        have h2 : p.x⁻¹ * (p.x * p.y) = p.x⁻¹ * (p.x * (p.w * (p.z * p.x⁻¹))) :=
          congrArg (fun u => p.x⁻¹ * u) h1.symm
        rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.inv_mul_cancel p.x hx, Rat.one_mul, Rat.one_mul] at h2
        exact h2
    · intro q hq
      apply atiyahXMinus_ext hq
      cases hs : q.slope with
      | infty =>
        have heq := q.eq_minus
        change q.pt = p at hq; rw [hs, hq] at heq
        exact absurd heq.1 hx
      | finite t =>
        have heq := q.eq_minus
        change q.pt = p at hq; rw [hs, hq] at heq
        have ht : t = p.z * p.x⁻¹ := rat_eq_div_of_mul_eq hx heq.1
        rw [ht]
  · have hx0 : p.x = 0 := Decidable.of_not_not hx
    by_cases hw : p.w ≠ 0
    · refine ⟨⟨p, .finite (p.y * p.w⁻¹), ?_⟩, rfl, ?_⟩
      · refine ⟨?_, ?_⟩
        · have hc := p.eq_cone
          rw [hx0, Rat.zero_mul] at hc
          have hz0 : p.z = 0 := rat_mul_eq_zero_iff p.w p.z (by rw [Rat.mul_comm, ← hc]) hw
          rw [hz0, hx0, Rat.zero_mul]
        · rw [Rat.mul_comm p.y p.w⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel p.w hw, Rat.one_mul]
      · intro q hq
        apply atiyahXMinus_ext hq
        cases hs : q.slope with
        | infty =>
          have heq := q.eq_minus
          change q.pt = p at hq; rw [hs, hq] at heq
          exact absurd heq.2 hw
        | finite t =>
          have heq := q.eq_minus
          change q.pt = p at hq; rw [hs, hq] at heq
          have ht : t = p.y * p.w⁻¹ := rat_eq_div_of_mul_eq hw heq.2
          rw [ht]
    · have hw0 : p.w = 0 := Decidable.of_not_not hw
      refine ⟨⟨p, .infty, ⟨hx0, hw0⟩⟩, rfl, ?_⟩
      intro q hq
      apply atiyahXMinus_ext hq
      cases hs : q.slope with
      | infty => rfl
      | finite t =>
        have heq := q.eq_minus
        change q.pt = p at hq; rw [hs, hq] at heq; dsimp only at heq; rw [hx0, hw0, Rat.zero_mul] at heq
        exfalso
        apply hp
        cases p with
        | mk px py pz pw _ =>
          simp only at hx0 hw0 heq
          subst hx0 hw0
          rcases heq with ⟨hz0, hy0⟩
          subst hz0 hy0
          rfl

private lemma existsUnique_atiyahXPlus_ne (p : QuadricCone) (hp : p ≠ coneOrigin) :
    ∃! q : AtiyahXPlus, fPlus q = p := by
  by_cases hx : p.x ≠ 0
  · refine ⟨⟨p, .finite (p.w * p.x⁻¹), ?_⟩, rfl, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [Rat.mul_comm p.w p.x⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel p.x hx, Rat.one_mul]
      · have hc := p.eq_cone
        have h1 : p.x * (p.z * (p.w * p.x⁻¹)) = p.x * p.y := by
          calc p.x * (p.z * (p.w * p.x⁻¹))
              = (p.x * p.x⁻¹) * (p.z * p.w) := by
                rw [Rat.mul_comm p.w p.x⁻¹, ← Rat.mul_assoc p.z, Rat.mul_comm p.z p.x⁻¹,
                  ← Rat.mul_assoc p.x, ← Rat.mul_assoc p.x, Rat.mul_assoc (p.x * p.x⁻¹)]
            _ = p.z * p.w := by rw [Rat.mul_inv_cancel p.x hx, Rat.one_mul]
            _ = p.x * p.y := hc.symm
        have h2 : p.x⁻¹ * (p.x * p.y) = p.x⁻¹ * (p.x * (p.z * (p.w * p.x⁻¹))) :=
          congrArg (fun u => p.x⁻¹ * u) h1.symm
        rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.inv_mul_cancel p.x hx, Rat.one_mul, Rat.one_mul] at h2
        exact h2
    · intro q hq
      apply atiyahXPlus_ext hq
      cases hs : q.slope with
      | infty =>
        have heq := q.eq_plus
        change q.pt = p at hq; rw [hs, hq] at heq
        exact absurd heq.1 hx
      | finite t =>
        have heq := q.eq_plus
        change q.pt = p at hq; rw [hs, hq] at heq
        have ht : t = p.w * p.x⁻¹ := rat_eq_div_of_mul_eq hx heq.1
        rw [ht]
  · have hx0 : p.x = 0 := Decidable.of_not_not hx
    by_cases hz : p.z ≠ 0
    · refine ⟨⟨p, .finite (p.y * p.z⁻¹), ?_⟩, rfl, ?_⟩
      · refine ⟨?_, ?_⟩
        · have hc := p.eq_cone
          rw [hx0, Rat.zero_mul] at hc
          have hw0 : p.w = 0 := rat_mul_eq_zero_iff p.z p.w hc.symm hz
          rw [hw0, hx0, Rat.zero_mul]
        · rw [Rat.mul_comm p.y p.z⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel p.z hz, Rat.one_mul]
      · intro q hq
        apply atiyahXPlus_ext hq
        cases hs : q.slope with
        | infty =>
          have heq := q.eq_plus
          change q.pt = p at hq; rw [hs, hq] at heq
          exact absurd heq.2 hz
        | finite t =>
          have heq := q.eq_plus
          change q.pt = p at hq; rw [hs, hq] at heq
          have ht : t = p.y * p.z⁻¹ := rat_eq_div_of_mul_eq hz heq.2
          rw [ht]
    · have hz0 : p.z = 0 := Decidable.of_not_not hz
      refine ⟨⟨p, .infty, ⟨hx0, hz0⟩⟩, rfl, ?_⟩
      intro q hq
      apply atiyahXPlus_ext hq
      cases hs : q.slope with
      | infty => rfl
      | finite t =>
        have heq := q.eq_plus
        change q.pt = p at hq; rw [hs, hq] at heq; dsimp only at heq; rw [hx0, hz0, Rat.zero_mul] at heq
        exfalso
        apply hp
        cases p with
        | mk px py pz pw _ =>
          simp only at hx0 hz0 heq
          subst hx0 hz0
          rcases heq with ⟨hw0, hy0⟩
          subst hw0 hy0
          rfl

lemma part2_atiyah_flop :
    (∀ x1 w1 t1 x2 w2 t2 : ℚ,
      chartMinusU0 x1 w1 t1 = chartMinusU0 x2 w2 t2 → x1 = x2 ∧ w1 = w2 ∧ t1 = t2) ∧
    (∀ p : QuadricCone, p ≠ coneOrigin → ∃! q : AtiyahXMinus, fMinus q = p) ∧
    (∀ s : P1Point, ∃! q : AtiyahXMinus, fMinus q = coneOrigin ∧ q.slope = s) ∧
    (∀ p : QuadricCone, p ≠ coneOrigin → ∃! q : AtiyahXPlus, fPlus q = p) ∧
    (∀ s : P1Point, ∃! q : AtiyahXPlus, fPlus q = coneOrigin ∧ q.slope = s) := by
  refine ⟨?_, existsUnique_atiyahXMinus_ne, ?_, existsUnique_atiyahXPlus_ne, ?_⟩
  · intro x1 w1 t1 x2 w2 t2 h
    have hpt : (chartMinusU0 x1 w1 t1).pt = (chartMinusU0 x2 w2 t2).pt :=
      congrArg AtiyahXMinus.pt h
    have hsl : (chartMinusU0 x1 w1 t1).slope = (chartMinusU0 x2 w2 t2).slope :=
      congrArg AtiyahXMinus.slope h
    have hx : x1 = x2 := congrArg QuadricCone.x hpt
    have hw : w1 = w2 := congrArg QuadricCone.w hpt
    have ht : t1 = t2 := P1Point.finite.inj hsl
    exact ⟨hx, hw, ht⟩
  · intro s
    have heq : match s with
        | .finite t => coneOrigin.z = coneOrigin.x * t ∧ coneOrigin.y = coneOrigin.w * t
        | .infty => coneOrigin.x = 0 ∧ coneOrigin.w = 0 := by
      cases s with
      | finite t => exact ⟨(Rat.zero_mul t).symm, (Rat.zero_mul t).symm⟩
      | infty => exact ⟨rfl, rfl⟩
    refine ⟨⟨coneOrigin, s, heq⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro q ⟨hpt, hsl⟩
    exact atiyahXMinus_ext hpt hsl
  · intro s
    have heq : match s with
        | .finite t => coneOrigin.w = coneOrigin.x * t ∧ coneOrigin.y = coneOrigin.z * t
        | .infty => coneOrigin.x = 0 ∧ coneOrigin.z = 0 := by
      cases s with
      | finite t => exact ⟨(Rat.zero_mul t).symm, (Rat.zero_mul t).symm⟩
      | infty => exact ⟨rfl, rfl⟩
    refine ⟨⟨coneOrigin, s, heq⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro q ⟨hpt, hsl⟩
    exact atiyahXPlus_ext hpt hsl

lemma part3_blowup_origin :
    (∀ q : BlowupOrigin, fMinus (toXMinus q) = fOrig q ∧ fPlus (toXPlus q) = fOrig q) ∧
    (∀ p : QuadricCone, p ≠ coneOrigin → ∃! q : BlowupOrigin, fOrig q = p) ∧
    (∀ s1 s2 : P1Point, ∃! q : BlowupOrigin,
      fOrig q = coneOrigin ∧ q.sMinus = s1 ∧ q.sPlus = s2) := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro p hp
    rcases existsUnique_atiyahXMinus_ne p hp with ⟨qm, hqm, hum⟩
    rcases existsUnique_atiyahXPlus_ne p hp with ⟨qp, hqp, hup⟩
    have hm : match qm.slope with
        | .finite t => p.z = p.x * t ∧ p.y = p.w * t
        | .infty => p.x = 0 ∧ p.w = 0 := hqm ▸ qm.eq_minus
    have hpl : match qp.slope with
        | .finite t => p.w = p.x * t ∧ p.y = p.z * t
        | .infty => p.x = 0 ∧ p.z = 0 := hqp ▸ qp.eq_plus
    refine ⟨⟨p, qm.slope, qp.slope, hm, hpl⟩, rfl, ?_⟩
    intro q hq
    have h1 : toXMinus q = qm := hum (toXMinus q) hq
    have h2 : toXPlus q = qp := hup (toXPlus q) hq
    exact blowupOrigin_ext hq (congrArg AtiyahXMinus.slope h1) (congrArg AtiyahXPlus.slope h2)
  · intro s1 s2
    have h1 : match s1 with
        | .finite t => coneOrigin.z = coneOrigin.x * t ∧ coneOrigin.y = coneOrigin.w * t
        | .infty => coneOrigin.x = 0 ∧ coneOrigin.w = 0 := by
      cases s1 with
      | finite t => exact ⟨(Rat.zero_mul t).symm, (Rat.zero_mul t).symm⟩
      | infty => exact ⟨rfl, rfl⟩
    have h2 : match s2 with
        | .finite t => coneOrigin.w = coneOrigin.x * t ∧ coneOrigin.y = coneOrigin.z * t
        | .infty => coneOrigin.x = 0 ∧ coneOrigin.z = 0 := by
      cases s2 with
      | finite t => exact ⟨(Rat.zero_mul t).symm, (Rat.zero_mul t).symm⟩
      | infty => exact ⟨rfl, rfl⟩
    refine ⟨⟨coneOrigin, s1, s2, h1, h2⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    rintro q ⟨hpt, hs1, hs2⟩
    exact blowupOrigin_ext hpt hs1 hs2

lemma part4_kollar_mori :
    (∀ (data : SmallContractionData) (H : data.ClX),
      0 < data.intC H →
      ∀ (m : ℕ) (L : data.PicY), 1 ≤ m → data.smulY m (data.fPush H) ≠ data.toCl L) ∧
    ∃ (data : SmallContractionData) (H : data.ClX), 0 < data.intC H := by
  refine ⟨?_, ?_⟩
  · intro data H hpos m L hm heq
    have hpush : data.fPush (data.smulX m H) = data.fPush (data.fPull L) := by
      rw [data.fPush_smul, data.fPush_fPull, heq]
    have hcl : data.smulX m H = data.fPull L := data.fPush_injective hpush
    have hint : (m : ℤ) * data.intC H = 0 := by
      calc (m : ℤ) * data.intC H
          = data.intC (data.smulX m H) := (data.intC_smul m H).symm
        _ = data.intC (data.fPull L) := congrArg data.intC hcl
        _ = 0 := data.intC_fPull L
    have hpos_m : (0 : ℤ) < (m : ℤ) := by omega
    have hpos_prod : (0 : ℤ) < (m : ℤ) * data.intC H := Int.mul_pos hpos_m hpos
    omega
  · refine ⟨{
      ClX := ℤ
      ClY := ℤ
      PicY := PUnit
      smulX := fun m d => (m : ℤ) * d
      smulY := fun m d => (m : ℤ) * d
      fPush := id
      fPull := fun _ => 0
      toCl := fun _ => 0
      intC := id
      fPush_injective := Function.injective_id
      fPush_smul := fun _ _ => rfl
      fPush_fPull := fun _ => rfl
      intC_smul := fun _ _ => rfl
      intC_fPull := fun _ => rfl
    }, 1, by change (0 : ℤ) < 1; omega⟩

end OMA.P_mo_302089

open OMA.S_mo_302089 OMA.P_mo_302089 in
theorem OMA.solution : type_of% @OMA.S_mo_302089.main :=
  ⟨part1_segre_non_qcartier, part2_atiyah_flop, part3_blowup_origin, part4_kollar_mori⟩

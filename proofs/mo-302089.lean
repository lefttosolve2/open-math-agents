import OMAStatements.S_mo_302089
import Mathlib

/-!
Power series part: a product of monomials is a monomial (`hmm`, via a four-fold delta
sum `hdelta`), the Segre ring is closed under products term by term, and if `g` lies in
the `m`-th symbolic power then the coefficient of `a^m c^k d^l` (`k + l = m`) in `g u` is
`g(m,0,k,l) u(0)` (`hcoef`); comparing the coefficients of `a^m c^m` and `a^m d^m` in
`g u` and of `a^m d^m` in `g v` gives a contradiction.
Geometric part: for a point of the cone other than the vertex there is exactly one slope
(`SLm`), which gives all the unique-existence statements; over the vertex every slope
works.  The last part is the usual injectivity argument, with an integer-valued witness.
-/

open OMA.S_mo_302089 in
theorem OMA.solution : type_of% @OMA.S_mo_302089.main := by
  have hmon : ∀ a b c d : ℕ, a + b = c + d → InSegreRing (fps4Monom a b c d) := by
    intro a b c d h i j k l hne
    show (if i = a ∧ j = b ∧ k = c ∧ l = d then (1 : ℚ) else 0) = 0
    rw [if_neg (by omega)]
  have hdelta : ∀ (n1 n2 n3 n4 a b c d : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℚ),
      (∑ i ∈ Finset.range (n1 + 1), ∑ j ∈ Finset.range (n2 + 1), ∑ k ∈ Finset.range (n3 + 1),
        ∑ l ∈ Finset.range (n4 + 1), (if i = a ∧ j = b ∧ k = c ∧ l = d then F i j k l else 0)) =
      if a ≤ n1 ∧ b ≤ n2 ∧ c ≤ n3 ∧ d ≤ n4 then F a b c d else 0 := by
    intro n1 n2 n3 n4 a b c d F
    by_cases h : a ≤ n1 ∧ b ≤ n2 ∧ c ≤ n3 ∧ d ≤ n4
    · obtain ⟨ha, hb, hc, hd⟩ := h
      rw [if_pos ⟨ha, hb, hc, hd⟩]
      refine (Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr (by omega))
        (fun i _ hi => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ =>
          Finset.sum_eq_zero fun l _ => if_neg (fun hh => hi hh.1))).trans ?_
      refine (Finset.sum_eq_single_of_mem b (Finset.mem_range.mpr (by omega))
        (fun j _ hj => Finset.sum_eq_zero fun k _ =>
          Finset.sum_eq_zero fun l _ => if_neg (fun hh => hj hh.2.1))).trans ?_
      refine (Finset.sum_eq_single_of_mem c (Finset.mem_range.mpr (by omega))
        (fun k _ hk => Finset.sum_eq_zero fun l _ => if_neg (fun hh => hk hh.2.2.1))).trans ?_
      refine (Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (by omega))
        (fun l _ hl => if_neg (fun hh => hl hh.2.2.2))).trans ?_
      exact if_pos ⟨rfl, rfl, rfl, rfl⟩
    · rw [if_neg h]
      exact Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
        Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l hl =>
          if_neg (fun hh => h (by
            rw [Finset.mem_range] at hi hj hk hl
            omega))
  have hmm : ∀ a b c d a' b' c' d' p1 p2 p3 p4 : ℕ,
      fps4Mul (fps4Monom a b c d) (fps4Monom a' b' c' d') (p1, p2, p3, p4) =
        fps4Monom (a + a') (b + b') (c + c') (d + d') (p1, p2, p3, p4) := by
    intro a b c d a' b' c' d' p1 p2 p3 p4
    show (∑ i ∈ Finset.range (p1 + 1), ∑ j ∈ Finset.range (p2 + 1),
        ∑ k ∈ Finset.range (p3 + 1), ∑ l ∈ Finset.range (p4 + 1),
          (if i = a ∧ j = b ∧ k = c ∧ l = d then (1 : ℚ) else 0) *
            fps4Monom a' b' c' d' (p1 - i, p2 - j, p3 - k, p4 - l)) =
      fps4Monom (a + a') (b + b') (c + c') (d + d') (p1, p2, p3, p4)
    simp only [ite_mul, one_mul, zero_mul]
    refine (hdelta p1 p2 p3 p4 a b c d
      (fun i j k l => fps4Monom a' b' c' d' (p1 - i, p2 - j, p3 - k, p4 - l))).trans ?_
    show (if a ≤ p1 ∧ b ≤ p2 ∧ c ≤ p3 ∧ d ≤ p4 then
        (if p1 - a = a' ∧ p2 - b = b' ∧ p3 - c = c' ∧ p4 - d = d' then (1 : ℚ) else 0) else 0) =
      if p1 = a + a' ∧ p2 = b + b' ∧ p3 = c + c' ∧ p4 = d + d' then 1 else 0
    by_cases h : p1 = a + a' ∧ p2 = b + b' ∧ p3 = c + c' ∧ p4 = d + d'
    · rw [if_pos (show a ≤ p1 ∧ b ≤ p2 ∧ c ≤ p3 ∧ d ≤ p4 by omega),
        if_pos (show p1 - a = a' ∧ p2 - b = b' ∧ p3 - c = c' ∧ p4 - d = d' by omega), if_pos h]
    · rw [if_neg h]
      by_cases h2 : a ≤ p1 ∧ b ≤ p2 ∧ c ≤ p3 ∧ d ≤ p4
      · rw [if_pos h2,
          if_neg (show ¬ (p1 - a = a' ∧ p2 - b = b' ∧ p3 - c = c' ∧ p4 - d = d') by omega)]
      · rw [if_neg h2]
  have hcoef : ∀ (m : ℕ) (g u : FPS4) (k0 l0 : ℕ), InSymbPower m g → k0 + l0 = m →
      fps4Mul g u (m, 0, k0, l0) = g (m, 0, k0, l0) * u (0, 0, 0, 0) := by
    rintro m g u k0 l0 ⟨hgS, hgm⟩ hkl
    show (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (0 + 1),
        ∑ k ∈ Finset.range (k0 + 1), ∑ l ∈ Finset.range (l0 + 1),
          g (i, j, k, l) * u (m - i, 0 - j, k0 - k, l0 - l)) =
      g (m, 0, k0, l0) * u (0, 0, 0, 0)
    refine (Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))
      (fun i hi hne => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ =>
        Finset.sum_eq_zero fun l _ => by
          rw [hgm i j k l (by
            rw [Finset.mem_range] at hi
            omega), zero_mul])).trans ?_
    refine (Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))
      (fun j hj hne => absurd (by
        rw [Finset.mem_range] at hj
        omega) hne)).trans ?_
    refine (Finset.sum_eq_single_of_mem k0 (Finset.mem_range.mpr (by omega))
      (fun k hk hne => Finset.sum_eq_zero fun l hl => by
        rw [hgS m 0 k l (by
          rw [Finset.mem_range] at hk hl
          omega), zero_mul])).trans ?_
    refine (Finset.sum_eq_single_of_mem l0 (Finset.mem_range.mpr (by omega))
      (fun l hl hne => by
        rw [hgS m 0 k0 l (by
          rw [Finset.mem_range] at hl
          omega), zero_mul])).trans ?_
    simp only [Nat.sub_self]
  have SL : ∀ x y z w : ℚ, x * y = z * w → ¬ (x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0) →
      ((∃ t, (z = x * t ∧ y = w * t) ∧ (∀ t', z = x * t' ∧ y = w * t' → t' = t) ∧
          ¬ (x = 0 ∧ w = 0)) ∨
        ((x = 0 ∧ w = 0) ∧ ∀ t', ¬ (z = x * t' ∧ y = w * t'))) := by
    intro x y z w hxy hne
    by_cases hx : x = 0
    · by_cases hw : w = 0
      · right
        refine ⟨⟨hx, hw⟩, fun t' h => hne ⟨hx, ?_, ?_, hw⟩⟩
        · rw [h.2, hw, zero_mul]
        · rw [h.1, hx, zero_mul]
      · left
        have hz : z = 0 := by
          have h0 : z * w = 0 := by rw [← hxy, hx, zero_mul]
          exact (mul_eq_zero.mp h0).resolve_right hw
        refine ⟨w⁻¹ * y, ⟨?_, (mul_inv_cancel_left₀ hw y).symm⟩, ?_, fun h => hw h.2⟩
        · rw [hz, hx, zero_mul]
        · intro t' h
          rw [h.2, inv_mul_cancel_left₀ hw]
    · left
      refine ⟨x⁻¹ * z, ⟨(mul_inv_cancel_left₀ hx z).symm, ?_⟩, ?_, fun h => hx h.1⟩
      · calc y = x⁻¹ * (x * y) := (inv_mul_cancel_left₀ hx y).symm
          _ = w * (x⁻¹ * z) := by
            rw [hxy]
            ring
      · intro t' h
        rw [h.1, inv_mul_cancel_left₀ hx]
  have SLm : ∀ x y z w : ℚ, x * y = z * w → ¬ (x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0) →
      ∃ s : P1Point,
        (match s with
          | .finite t => z = x * t ∧ y = w * t
          | .infty => x = 0 ∧ w = 0) ∧
        ∀ s' : P1Point,
          (match s' with
            | .finite t => z = x * t ∧ y = w * t
            | .infty => x = 0 ∧ w = 0) → s' = s := by
    intro x y z w hxy hne
    rcases SL x y z w hxy hne with ⟨t, ht, huniq, hninf⟩ | ⟨hinf, hnofin⟩
    · refine ⟨.finite t, ht, ?_⟩
      intro s' hs'
      cases s' with
      | finite t' => rw [huniq t' hs']
      | infty => exact (hninf hs').elim
    · refine ⟨.infty, hinf, ?_⟩
      intro s' hs'
      cases s' with
      | finite t' => exact (hnofin t' hs').elim
      | infty => rfl
  have horig : ∀ s : P1Point,
      (match s with
        | .finite t => (0 : ℚ) = 0 * t ∧ (0 : ℚ) = 0 * t
        | .infty => (0 : ℚ) = 0 ∧ (0 : ℚ) = 0) := by
    intro s
    cases s with
    | finite t => exact ⟨(zero_mul t).symm, (zero_mul t).symm⟩
    | infty => exact ⟨rfl, rfl⟩
  have QCext : ∀ p p' : QuadricCone, p.x = p'.x → p.y = p'.y → p.z = p'.z → p.w = p'.w →
      p = p' := by
    intro p p' h1 h2 h3 h4
    obtain ⟨x, y, z, w, e⟩ := p
    obtain ⟨x', y', z', w', e'⟩ := p'
    have a1 : x = x' := h1
    have a2 : y = y' := h2
    have a3 : z = z' := h3
    have a4 : w = w' := h4
    subst a1
    subst a2
    subst a3
    subst a4
    rfl
  have XMext : ∀ q q' : AtiyahXMinus, q.pt = q'.pt → q.slope = q'.slope → q = q' := by
    intro q q' h1 h2
    obtain ⟨pt, s, e⟩ := q
    obtain ⟨pt', s', e'⟩ := q'
    have a1 : pt = pt' := h1
    have a2 : s = s' := h2
    subst a1
    subst a2
    rfl
  have XPext : ∀ q q' : AtiyahXPlus, q.pt = q'.pt → q.slope = q'.slope → q = q' := by
    intro q q' h1 h2
    obtain ⟨pt, s, e⟩ := q
    obtain ⟨pt', s', e'⟩ := q'
    have a1 : pt = pt' := h1
    have a2 : s = s' := h2
    subst a1
    subst a2
    rfl
  have BOext : ∀ q q' : BlowupOrigin, q.pt = q'.pt → q.sMinus = q'.sMinus →
      q.sPlus = q'.sPlus → q = q' := by
    intro q q' h1 h2 h3
    obtain ⟨pt, s, r, e, e2⟩ := q
    obtain ⟨pt', s', r', e', e2'⟩ := q'
    have a1 : pt = pt' := h1
    have a2 : s = s' := h2
    have a3 : r = r' := h3
    subst a1
    subst a2
    subst a3
    rfl
  have hneM : ∀ p : QuadricCone, p ≠ coneOrigin →
      ¬ (p.x = 0 ∧ p.y = 0 ∧ p.z = 0 ∧ p.w = 0) := by
    intro p hp h
    exact hp (QCext p coneOrigin h.1 h.2.1 h.2.2.1 h.2.2.2)
  have hneP : ∀ p : QuadricCone, p ≠ coneOrigin →
      ¬ (p.x = 0 ∧ p.y = 0 ∧ p.w = 0 ∧ p.z = 0) := by
    intro p hp h
    exact hp (QCext p coneOrigin h.1 h.2.1 h.2.2.2 h.2.2.1)
  have hcP : ∀ p : QuadricCone, p.x * p.y = p.w * p.z := by
    intro p
    rw [p.eq_cone, mul_comm]
  refine ⟨⟨hmon 1 0 1 0 rfl, hmon 0 1 0 1 rfl, hmon 1 0 0 1 rfl, hmon 0 1 1 0 rfl, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨fun q => ⟨rfl, rfl⟩, ?_, ?_⟩, ?_, ?_⟩
  · funext p
    obtain ⟨p1, p2, p3, p4⟩ := p
    exact (hmm 1 0 1 0 0 1 0 1 p1 p2 p3 p4).trans (hmm 1 0 0 1 0 1 1 0 p1 p2 p3 p4).symm
  · intro f g hf hg i j k l hne
    show (∑ i' ∈ Finset.range (i + 1), ∑ j' ∈ Finset.range (j + 1),
        ∑ k' ∈ Finset.range (k + 1), ∑ l' ∈ Finset.range (l + 1),
          f (i', j', k', l') * g (i - i', j - j', k - k', l - l')) = 0
    refine Finset.sum_eq_zero fun i' hi => Finset.sum_eq_zero fun j' hj =>
      Finset.sum_eq_zero fun k' hk => Finset.sum_eq_zero fun l' hl => ?_
    rw [Finset.mem_range] at hi hj hk hl
    by_cases h : i' + j' = k' + l'
    · rw [hg _ _ _ _ (by omega), mul_zero]
    · rw [hf _ _ _ _ h, zero_mul]
  · intro m hm
    refine ⟨⟨hmon m 0 m 0 (by omega), ?_⟩, ⟨hmon m 0 0 m (by omega), ?_⟩, ?_⟩
    · intro i j k l hlt
      show (if i = m ∧ j = 0 ∧ k = m ∧ l = 0 then (1 : ℚ) else 0) = 0
      rw [if_neg (by omega)]
    · intro i j k l hlt
      show (if i = m ∧ j = 0 ∧ k = 0 ∧ l = m then (1 : ℚ) else 0) = 0
      rw [if_neg (by omega)]
    · rintro ⟨g, u, v, hg, -, -, hgu, hgv⟩
      have c1 := hcoef m g u m 0 hg (by omega)
      have c2 := hcoef m g u 0 m hg (by omega)
      have c3 := hcoef m g v 0 m hg (by omega)
      rw [hgu] at c1 c2
      rw [hgv] at c3
      have e1 : fps4Monom m 0 m 0 (m, 0, m, 0) = 1 := if_pos ⟨rfl, rfl, rfl, rfl⟩
      have e2 : fps4Monom m 0 m 0 (m, 0, 0, m) = 0 := if_neg (fun h => by
        have h3 : (0 : ℕ) = m := h.2.2.1
        omega)
      have e3 : fps4Monom m 0 0 m (m, 0, 0, m) = 1 := if_pos ⟨rfl, rfl, rfl, rfl⟩
      rw [e1] at c1
      rw [e2] at c2
      rw [e3] at c3
      have hu0 : u (0, 0, 0, 0) ≠ 0 := by
        intro h
        rw [h, mul_zero] at c1
        exact one_ne_zero c1
      have hg0 : g (m, 0, 0, m) ≠ 0 := by
        intro h
        rw [h, zero_mul] at c3
        exact one_ne_zero c3
      exact mul_ne_zero hg0 hu0 c2.symm
  · intro x1 w1 t1 x2 w2 t2 h
    have h1 : x1 = x2 := congrArg (fun q => q.pt.x) h
    have h2 : w1 = w2 := congrArg (fun q => q.pt.w) h
    have h3 : P1Point.finite t1 = P1Point.finite t2 := congrArg AtiyahXMinus.slope h
    exact ⟨h1, h2, P1Point.finite.inj h3⟩
  · intro p hp
    obtain ⟨s, hs, hu⟩ := SLm p.x p.y p.z p.w p.eq_cone (hneM p hp)
    refine ⟨⟨p, s, hs⟩, rfl, ?_⟩
    intro q hq
    have hq' : q.pt = p := hq
    refine XMext _ _ hq' (hu q.slope ?_)
    have e := q.eq_minus
    rw [hq'] at e
    exact e
  · intro s
    exact ⟨⟨coneOrigin, s, horig s⟩, ⟨rfl, rfl⟩, fun q hq => XMext _ _ hq.1 hq.2⟩
  · intro p hp
    obtain ⟨s, hs, hu⟩ := SLm p.x p.y p.w p.z (hcP p) (hneP p hp)
    refine ⟨⟨p, s, hs⟩, rfl, ?_⟩
    intro q hq
    have hq' : q.pt = p := hq
    refine XPext _ _ hq' (hu q.slope ?_)
    have e := q.eq_plus
    rw [hq'] at e
    exact e
  · intro s
    exact ⟨⟨coneOrigin, s, horig s⟩, ⟨rfl, rfl⟩, fun q hq => XPext _ _ hq.1 hq.2⟩
  · intro p hp
    obtain ⟨s, hs, hu⟩ := SLm p.x p.y p.z p.w p.eq_cone (hneM p hp)
    obtain ⟨r, hr, hv⟩ := SLm p.x p.y p.w p.z (hcP p) (hneP p hp)
    refine ⟨⟨p, s, r, hs, hr⟩, rfl, ?_⟩
    intro q hq
    have hq' : q.pt = p := hq
    refine BOext _ _ hq' (hu q.sMinus ?_) (hv q.sPlus ?_)
    · have e := q.eq_m
      rw [hq'] at e
      exact e
    · have e := q.eq_p
      rw [hq'] at e
      exact e
  · intro s1 s2
    exact ⟨⟨coneOrigin, s1, s2, horig s1, horig s2⟩, ⟨rfl, rfl, rfl⟩,
      fun q hq => BOext _ _ hq.1 hq.2.1 hq.2.2⟩
  · intro data H hH m L hm heq
    have h1 : data.fPush (data.smulX m H) = data.fPush (data.fPull L) := by
      rw [data.fPush_smul, data.fPush_fPull, heq]
    have h2 := data.fPush_injective h1
    have h3 := congrArg data.intC h2
    rw [data.intC_smul, data.intC_fPull] at h3
    have hm' : (0 : ℤ) < (m : ℤ) := by omega
    have h4 := mul_pos hm' hH
    linarith
  · exact ⟨{ ClX := ℤ
             ClY := ℤ
             PicY := Unit
             smulX := fun m D => (m : ℤ) * D
             smulY := fun m D => (m : ℤ) * D
             fPush := fun D => D
             fPull := fun _ => 0
             toCl := fun _ => 0
             intC := fun D => D
             fPush_injective := fun _ _ h => h
             fPush_smul := fun _ _ => rfl
             fPush_fPull := fun _ => rfl
             intC_smul := fun _ _ => rfl
             intC_fPull := fun _ => rfl }, (1 : ℤ), Int.one_pos⟩

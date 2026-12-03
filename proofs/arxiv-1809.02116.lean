import OMAStatements.S_arxiv_1809_02116

-- Problem: Modularization of small quantum groups
-- Upstream: formal-conjectures statements/arxiv-1809.02116.lean:0 (declaration OMA.S_arxiv_1809_02116.main)
-- Credit: @pich (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_02116.main := by
  intro n m hm Q
  -- scalar rule for quadratic maps over ℤ
  have hsmul : ∀ (R : QuadraticMap ℤ (OMA.S_arxiv_1809_02116.CyclicProduct m)
      OMA.S_arxiv_1809_02116.Values) (a : ℤ) (x : OMA.S_arxiv_1809_02116.CyclicProduct m),
      R (a • x) = (a * a) • R x := by
    intro R a x
    first
    | exact R.map_smul a x
    | exact QuadraticMap.map_smul R a x
    | simp [QuadraticMap.map_smul]
  -- bilinearity of the polar form
  have hpsmulL : ∀ (R : QuadraticMap ℤ (OMA.S_arxiv_1809_02116.CyclicProduct m)
      OMA.S_arxiv_1809_02116.Values) (a : ℤ) (x y : OMA.S_arxiv_1809_02116.CyclicProduct m),
      QuadraticMap.polar (⇑R) (a • x) y = a • QuadraticMap.polar (⇑R) x y := by
    intro R a x y
    first
    | exact QuadraticMap.polar_smul_left R a x y
    | exact R.polar_smul_left a x y
    | exact QuadraticMap.polar_smul_left a x y
  have hpsmulR : ∀ (R : QuadraticMap ℤ (OMA.S_arxiv_1809_02116.CyclicProduct m)
      OMA.S_arxiv_1809_02116.Values) (a : ℤ) (x y : OMA.S_arxiv_1809_02116.CyclicProduct m),
      QuadraticMap.polar (⇑R) x (a • y) = a • QuadraticMap.polar (⇑R) x y := by
    intro R a x y
    first
    | exact QuadraticMap.polar_smul_right R a x y
    | exact R.polar_smul_right a x y
    | exact QuadraticMap.polar_smul_right a x y
  have hpaddL : ∀ (R : QuadraticMap ℤ (OMA.S_arxiv_1809_02116.CyclicProduct m)
      OMA.S_arxiv_1809_02116.Values) (x x' y : OMA.S_arxiv_1809_02116.CyclicProduct m),
      QuadraticMap.polar (⇑R) (x + x') y
        = QuadraticMap.polar (⇑R) x y + QuadraticMap.polar (⇑R) x' y := by
    intro R x x' y
    first
    | exact QuadraticMap.polar_add_left R x x' y
    | exact R.polar_add_left x x' y
    | exact QuadraticMap.polar_add_left x x' y
  have hpaddR : ∀ (R : QuadraticMap ℤ (OMA.S_arxiv_1809_02116.CyclicProduct m)
      OMA.S_arxiv_1809_02116.Values) (x y y' : OMA.S_arxiv_1809_02116.CyclicProduct m),
      QuadraticMap.polar (⇑R) x (y + y')
        = QuadraticMap.polar (⇑R) x y + QuadraticMap.polar (⇑R) x y' := by
    intro R x y y'
    first
    | exact QuadraticMap.polar_add_right R x y y'
    | exact R.polar_add_right x y y'
    | exact QuadraticMap.polar_add_right x y y'
  have hpzl : ∀ (R : QuadraticMap ℤ (OMA.S_arxiv_1809_02116.CyclicProduct m)
      OMA.S_arxiv_1809_02116.Values) (y : OMA.S_arxiv_1809_02116.CyclicProduct m),
      QuadraticMap.polar (⇑R) 0 y = 0 := by
    intro R y
    simp [QuadraticMap.polar]
  have hpzr : ∀ (R : QuadraticMap ℤ (OMA.S_arxiv_1809_02116.CyclicProduct m)
      OMA.S_arxiv_1809_02116.Values) (x : OMA.S_arxiv_1809_02116.CyclicProduct m),
      QuadraticMap.polar (⇑R) x 0 = 0 := by
    intro R x
    simp [QuadraticMap.polar]
  have hpsmul2 : ∀ (R : QuadraticMap ℤ (OMA.S_arxiv_1809_02116.CyclicProduct m)
      OMA.S_arxiv_1809_02116.Values) (a b : ℤ) (x y : OMA.S_arxiv_1809_02116.CyclicProduct m),
      QuadraticMap.polar (⇑R) (a • x) (b • y)
        = (a * b) • QuadraticMap.polar (⇑R) x y := by
    intro R a b x y
    rw [hpsmulL R, hpsmulR R, smul_smul]
  have hdef : ∀ (R : QuadraticMap ℤ (OMA.S_arxiv_1809_02116.CyclicProduct m)
      OMA.S_arxiv_1809_02116.Values) (x y : OMA.S_arxiv_1809_02116.CyclicProduct m),
      R (x + y) = R x + R y + QuadraticMap.polar (⇑R) x y := by
    intro R x y
    simp only [QuadraticMap.polar]
    abel
  have hcomm : ∀ (R : QuadraticMap ℤ (OMA.S_arxiv_1809_02116.CyclicProduct m)
      OMA.S_arxiv_1809_02116.Values) (x y : OMA.S_arxiv_1809_02116.CyclicProduct m),
      QuadraticMap.polar (⇑R) x y = QuadraticMap.polar (⇑R) y x := by
    intro R x y
    simp only [QuadraticMap.polar, add_comm x y]
    try abel
  have hdiag : ∀ (R : QuadraticMap ℤ (OMA.S_arxiv_1809_02116.CyclicProduct m)
      OMA.S_arxiv_1809_02116.Values) (x : OMA.S_arxiv_1809_02116.CyclicProduct m),
      R (x + x) = (4 : ℤ) • R x := by
    intro R x
    rw [← two_smul ℤ x, hsmul R]
    all_goals norm_num
  -- constants and conversion to ℂ
  have hzero : OMA.S_arxiv_1809_02116.asComplex (0 : OMA.S_arxiv_1809_02116.Values) = 1 := by
    unfold OMA.S_arxiv_1809_02116.asComplex
    first
    | rfl
    | simp
  have hconv : ∀ (a : ℤ) (z : OMA.S_arxiv_1809_02116.Values),
      OMA.S_arxiv_1809_02116.asComplex (a • z) = OMA.S_arxiv_1809_02116.asComplex z ^ a := by
    intro a z
    unfold OMA.S_arxiv_1809_02116.asComplex
    first
    | (rw [← Units.val_zpow_eq_zpow_val]; congr 1)
    | (rw [← Units.coe_zpow]; congr 1)
    all_goals (first | rfl | exact toMul_zsmul z a | simp)
  have hAg : ∀ (a : ℤ) (x : OMA.S_arxiv_1809_02116.CyclicProduct m),
      OMA.S_arxiv_1809_02116.asComplex (Q (a • x))
        = OMA.S_arxiv_1809_02116.asComplex (Q x) ^ (a * a) := by
    intro a x
    rw [hsmul Q, hconv]
  have hkill : ∀ i : Fin n, ((m i : ℤ)) • OMA.S_arxiv_1809_02116.generator m i = 0 := by
    intro i
    funext j
    by_cases h : j = i
    · subst h
      simp [OMA.S_arxiv_1809_02116.generator, ZMod.natCast_self]
    · simp [OMA.S_arxiv_1809_02116.generator, Pi.single_apply, h]
  have hsing : ∀ (i : Fin n) (c : ZMod (m i)),
      Pi.single i c = ((c.val : ℕ) : ℤ) • OMA.S_arxiv_1809_02116.generator m i := by
    intro i c
    haveI : NeZero (m i) := ⟨(hm i).ne'⟩
    funext j
    by_cases h : j = i
    · subst h
      first
      | simp [OMA.S_arxiv_1809_02116.generator]
      | simp [OMA.S_arxiv_1809_02116.generator, ZMod.natCast_zmod_val]
    · simp [OMA.S_arxiv_1809_02116.generator, Pi.single_apply, h]
  -- decomposition principle
  have hsumx : ∀ (x : OMA.S_arxiv_1809_02116.CyclicProduct m)
      (P : OMA.S_arxiv_1809_02116.CyclicProduct m → Prop), P 0 →
      (∀ a b : OMA.S_arxiv_1809_02116.CyclicProduct m, P a → P b → P (a + b)) →
      (∀ (i : Fin n) (c : ZMod (m i)), P (Pi.single i c)) → P x := by
    intro x P h0 hadd hbase'
    rw [← Finset.univ_sum_single x]
    exact Finset.sum_induction _ P hadd h0 (fun i _ => hbase' i (x i))
  -- arithmetic core
  have hgcdpow : ∀ (w : ℂ) (a b : ℕ), w ^ a = 1 → w ^ b = 1 → w ^ (Nat.gcd a b) = 1 := by
    intro w a b ha hb
    first
    | exact pow_gcd_eq_one w ha hb
    | exact (orderOf_dvd_iff_pow_eq_one).mp
        (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb))
  have hcore : ∀ (w : ℂ) (k : ℕ), w ≠ 0 → w ^ (k * k) = 1 → w ^ ((k + 1) * (k + 1)) = w →
      w ^ (Nat.gcd 2 k * k) = 1 := by
    intro w k hw0 h1 h2
    have e1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
    rw [e1, pow_succ, pow_add, h1, one_mul] at h2
    have h4 : w ^ (2 * k) = 1 := mul_right_cancel₀ hw0 (h2.trans (one_mul w).symm)
    have hg : Nat.gcd (k * k) (2 * k) = Nat.gcd 2 k * k := by
      first
      | (rw [Nat.gcd_mul_right, Nat.gcd_comm]; done)
      | (rw [Nat.mul_comm 2 k, Nat.gcd_mul_left, Nat.gcd_comm]; ring)
    have hfin := hgcdpow w (k * k) (2 * k) h1 h4
    rw [hg] at hfin
    exact hfin
  -- primitive roots
  have hprim : ∀ N : ℕ, 0 < N → IsPrimitiveRoot (OMA.S_arxiv_1809_02116.root N) N := by
    intro N hN
    exact Complex.isPrimitiveRoot_exp N hN.ne'
  have hunique : ∀ (w : ℂ) (N : ℕ), 0 < N → w ^ N = 1 →
      ∃! r : ℕ, r < N ∧ w = OMA.S_arxiv_1809_02116.root N ^ r := by
    intro w N hN hw
    haveI : NeZero N := ⟨hN.ne'⟩
    have hpN := hprim N hN
    have hex : ∃ i < N, OMA.S_arxiv_1809_02116.root N ^ i = w :=
      hpN.eq_pow_of_pow_eq_one hw
    obtain ⟨r, hr, hr'⟩ := hex
    refine ⟨r, ⟨hr, hr'.symm⟩, ?_⟩
    rintro s ⟨hs, hs'⟩
    exact hpN.pow_inj hs hr (hs'.symm.trans hr'.symm)
  have hNpos : ∀ i : Fin n, 0 < Nat.gcd 2 (m i) * m i :=
    fun i => Nat.mul_pos (Nat.gcd_pos_of_pos_right _ (hm i)) (hm i)
  -- the values at generators
  have hpow : ∀ i : Fin n,
      OMA.S_arxiv_1809_02116.asComplex (Q (OMA.S_arxiv_1809_02116.generator m i))
        ^ (Nat.gcd 2 (m i) * m i) = 1 := by
    intro i
    have hA0 : OMA.S_arxiv_1809_02116.asComplex (Q (OMA.S_arxiv_1809_02116.generator m i))
        ^ ((m i : ℤ) * (m i : ℤ)) = 1 := by
      rw [← hAg, hkill i]
      simp [hzero]
    have hB' : ((m i : ℤ) + 1) • OMA.S_arxiv_1809_02116.generator m i
        = OMA.S_arxiv_1809_02116.generator m i := by
      rw [add_smul, hkill i, zero_add, one_smul]
    have hB : OMA.S_arxiv_1809_02116.asComplex (Q (OMA.S_arxiv_1809_02116.generator m i))
        ^ (((m i : ℤ) + 1) * ((m i : ℤ) + 1))
        = OMA.S_arxiv_1809_02116.asComplex (Q (OMA.S_arxiv_1809_02116.generator m i)) := by
      rw [← hAg, hB']
    have hw0 : OMA.S_arxiv_1809_02116.asComplex (Q (OMA.S_arxiv_1809_02116.generator m i)) ≠ 0 := by
      unfold OMA.S_arxiv_1809_02116.asComplex
      exact Units.ne_zero _
    have h1 : OMA.S_arxiv_1809_02116.asComplex (Q (OMA.S_arxiv_1809_02116.generator m i))
        ^ (m i * m i) = 1 := by
      have e : ((m i : ℤ) * (m i : ℤ)) = ((m i * m i : ℕ) : ℤ) := by
        first
        | simp
        | norm_cast
        | (push_cast; ring)
      rw [e, zpow_natCast] at hA0
      exact hA0
    have h2 : OMA.S_arxiv_1809_02116.asComplex (Q (OMA.S_arxiv_1809_02116.generator m i))
        ^ ((m i + 1) * (m i + 1))
        = OMA.S_arxiv_1809_02116.asComplex (Q (OMA.S_arxiv_1809_02116.generator m i)) := by
      have e : ((m i : ℤ) + 1) * ((m i : ℤ) + 1) = (((m i + 1) * (m i + 1) : ℕ) : ℤ) := by
        first
        | simp
        | norm_cast
        | (push_cast; ring)
      rw [e, zpow_natCast] at hB
      exact hB
    exact hcore _ (m i) hw0 h1 h2
  -- the polar values at pairs of generators
  have hBL : ∀ (x y : OMA.S_arxiv_1809_02116.CyclicProduct m) (a : ℤ), a • x = 0 →
      OMA.S_arxiv_1809_02116.asComplex (QuadraticMap.polar (⇑Q) x y) ^ a = 1 := by
    intro x y a hx
    have h := hpsmulL Q a x y
    rw [hx, hpzl] at h
    rw [← hconv, ← h, hzero]
  have hBR : ∀ (x y : OMA.S_arxiv_1809_02116.CyclicProduct m) (a : ℤ), a • y = 0 →
      OMA.S_arxiv_1809_02116.asComplex (QuadraticMap.polar (⇑Q) x y) ^ a = 1 := by
    intro x y a hy
    have h := hpsmulR Q a x y
    rw [hy, hpzr] at h
    rw [← hconv, ← h, hzero]
  refine ⟨fun i => hunique _ _ (hNpos i) (hpow i), ?_, ?_⟩
  · intro i j hij
    have hBpos : 0 < Nat.gcd (m i) (m j) := Nat.gcd_pos_of_pos_left _ (hm i)
    have hi : OMA.S_arxiv_1809_02116.asComplex
        (QuadraticMap.polar (⇑Q) (OMA.S_arxiv_1809_02116.generator m i)
          (OMA.S_arxiv_1809_02116.generator m j)) ^ (m i) = 1 := by
      have h := hBL (OMA.S_arxiv_1809_02116.generator m i)
        (OMA.S_arxiv_1809_02116.generator m j) (m i : ℤ) (hkill i)
      rwa [zpow_natCast] at h
    have hj : OMA.S_arxiv_1809_02116.asComplex
        (QuadraticMap.polar (⇑Q) (OMA.S_arxiv_1809_02116.generator m i)
          (OMA.S_arxiv_1809_02116.generator m j)) ^ (m j) = 1 := by
      have h := hBR (OMA.S_arxiv_1809_02116.generator m i)
        (OMA.S_arxiv_1809_02116.generator m j) (m j : ℤ) (hkill j)
      rwa [zpow_natCast] at h
    exact hunique _ _ hBpos (hgcdpow _ _ _ hi hj)
  · intro Q' hgen hpol
    have hE : ∀ i j : Fin n,
        QuadraticMap.polar (⇑Q) (OMA.S_arxiv_1809_02116.generator m i)
            (OMA.S_arxiv_1809_02116.generator m j)
          = QuadraticMap.polar (⇑Q') (OMA.S_arxiv_1809_02116.generator m i)
            (OMA.S_arxiv_1809_02116.generator m j) := by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · exact hpol i j h
      · subst h
        simp only [QuadraticMap.polar]
        rw [hdiag Q, hdiag Q', hgen i]
      · rw [hcomm Q, hcomm Q']
        exact hpol j i h
    have hbase : ∀ (i j : Fin n) (c : ZMod (m i)) (d : ZMod (m j)),
        QuadraticMap.polar (⇑Q) (Pi.single i c) (Pi.single j d)
          = QuadraticMap.polar (⇑Q') (Pi.single i c) (Pi.single j d) := by
      intro i j c d
      rw [hsing i c, hsing j d, hpsmul2 Q, hpsmul2 Q', hE i j]
    have hsec : ∀ (i : Fin n) (c : ZMod (m i)) (y : OMA.S_arxiv_1809_02116.CyclicProduct m),
        QuadraticMap.polar (⇑Q) (Pi.single i c) y
          = QuadraticMap.polar (⇑Q') (Pi.single i c) y := by
      intro i c y
      refine hsumx y (fun y => QuadraticMap.polar (⇑Q) (Pi.single i c) y
        = QuadraticMap.polar (⇑Q') (Pi.single i c) y) ?_ ?_ ?_
      · simp only [hpzr]
      · intro a b ha hb
        have ha' : QuadraticMap.polar (⇑Q) (Pi.single i c) a
            = QuadraticMap.polar (⇑Q') (Pi.single i c) a := ha
        have hb' : QuadraticMap.polar (⇑Q) (Pi.single i c) b
            = QuadraticMap.polar (⇑Q') (Pi.single i c) b := hb
        show QuadraticMap.polar (⇑Q) (Pi.single i c) (a + b)
          = QuadraticMap.polar (⇑Q') (Pi.single i c) (a + b)
        rw [hpaddR Q, hpaddR Q', ha', hb']
      · intro j d
        exact hbase i j c d
    have hpolarGen : ∀ x y : OMA.S_arxiv_1809_02116.CyclicProduct m,
        QuadraticMap.polar (⇑Q) x y = QuadraticMap.polar (⇑Q') x y := by
      have key : ∀ x : OMA.S_arxiv_1809_02116.CyclicProduct m,
          ∀ y : OMA.S_arxiv_1809_02116.CyclicProduct m,
          QuadraticMap.polar (⇑Q) x y = QuadraticMap.polar (⇑Q') x y := by
        intro x
        refine hsumx x (fun x => ∀ y : OMA.S_arxiv_1809_02116.CyclicProduct m,
          QuadraticMap.polar (⇑Q) x y = QuadraticMap.polar (⇑Q') x y) ?_ ?_ ?_
        · intro y
          simp only [hpzl]
        · intro a b ha hb y
          have ha' : QuadraticMap.polar (⇑Q) a y = QuadraticMap.polar (⇑Q') a y := ha y
          have hb' : QuadraticMap.polar (⇑Q) b y = QuadraticMap.polar (⇑Q') b y := hb y
          show QuadraticMap.polar (⇑Q) (a + b) y = QuadraticMap.polar (⇑Q') (a + b) y
          rw [hpaddL Q, hpaddL Q', ha', hb']
        · intro i c
          exact fun y => hsec i c y
      intro x y
      exact key x y
    have hQ : ∀ x : OMA.S_arxiv_1809_02116.CyclicProduct m, Q x = Q' x := by
      intro x
      refine hsumx x (fun x => Q x = Q' x) ?_ ?_ ?_
      · simp
      · intro a b ha hb
        have ha' : Q a = Q' a := ha
        have hb' : Q b = Q' b := hb
        show Q (a + b) = Q' (a + b)
        rw [hdef Q a b, hdef Q' a b, ha', hb', hpolarGen a b]
      · intro i c
        show Q (Pi.single i c) = Q' (Pi.single i c)
        rw [hsing i c, hsmul Q, hsmul Q', hgen i]
    first
    | exact QuadraticMap.ext hQ
    | exact DFunLike.ext _ _ hQ

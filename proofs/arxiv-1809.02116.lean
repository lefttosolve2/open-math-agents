import OMAStatements.S_arxiv_1809_02116
import Mathlib

/-!
Every value Q(e_i) is killed by gcd(2, m_i) * m_i and every polar value by gcd(m_i, m_j), so these
are roots of unity of the given orders, with unique exponents. For uniqueness, the difference
D = Q - Q' has vanishing polar form on generators, hence everywhere by additivity, so D is additive
and vanishes on generators, hence D = 0.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_02116.main := by
  intro n m hm Q
  have hR : ∀ (N : ℕ), 0 < N → ∀ v : OMA.S_arxiv_1809_02116.Values, N • v = 0 →
      ∃! r : ℕ, r < N ∧ OMA.S_arxiv_1809_02116.asComplex v = OMA.S_arxiv_1809_02116.root N ^ r := by
    intro N hN v hv
    have h1 := congrArg Additive.toMul hv
    rw [toMul_nsmul, toMul_zero] at h1
    have h2 : ((Additive.toMul v : ℂˣ) : ℂ) ^ N = 1 := by
      rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
    have hprim := Complex.isPrimitiveRoot_exp N (Nat.pos_iff_ne_zero.mp hN)
    have hNe : NeZero N := ⟨hN.ne'⟩
    obtain ⟨r, hr, hr'⟩ := hprim.eq_pow_of_pow_eq_one h2
    refine ⟨r, ⟨hr, hr'.symm⟩, ?_⟩
    rintro s ⟨hs, hs'⟩
    exact hprim.pow_inj hs hr (hs'.symm.trans hr'.symm)
  have hG1 : ∀ i, ((m i : ℕ) : ℤ) • OMA.S_arxiv_1809_02116.generator m i = 0 := by
    intro i
    funext k
    by_cases h : k = i
    · subst h
      simp [OMA.S_arxiv_1809_02116.generator]
    · simp [OMA.S_arxiv_1809_02116.generator, h]
  have hG2 : ∀ i (a : ZMod (m i)), Pi.single i a =
      ((a.val : ℕ) : ℤ) • OMA.S_arxiv_1809_02116.generator m i := by
    intro i a
    have hNe : NeZero (m i) := ⟨(hm i).ne'⟩
    funext k
    by_cases h : k = i
    · subst h
      simp [OMA.S_arxiv_1809_02116.generator]
    · simp [OMA.S_arxiv_1809_02116.generator, h]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    apply hR
    · exact Nat.mul_pos (Nat.gcd_pos_of_pos_left _ two_pos) (hm i)
    have h1 : (((m i : ℕ) : ℤ) * (m i : ℕ)) • Q (OMA.S_arxiv_1809_02116.generator m i) = 0 := by
      rw [← QuadraticMap.map_smul, hG1 i, QuadraticMap.map_zero]
    have h2 : ((2 : ℤ) * (m i : ℕ)) • Q (OMA.S_arxiv_1809_02116.generator m i) = 0 := by
      have := QuadraticMap.polar_smul_left Q ((m i : ℕ) : ℤ) (OMA.S_arxiv_1809_02116.generator m i)
        (OMA.S_arxiv_1809_02116.generator m i)
      rw [hG1 i, QuadraticMap.polar_zero_left, QuadraticMap.polar_self, two_nsmul] at this
      rw [mul_comm, mul_smul, two_zsmul]
      exact this.symm
    rcases Nat.even_or_odd (m i) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hg : Nat.gcd 2 (m i) = 2 := Nat.gcd_eq_left ⟨t, by omega⟩
      rw [hg, ← natCast_zsmul]
      push_cast
      exact h2
    · have hg : Nat.gcd 2 (m i) = 1 := Nat.coprime_two_left.mpr ⟨t, ht⟩
      rw [hg, one_mul, ← natCast_zsmul]
      have hk : ((m i : ℕ) : ℤ) = 2 * t + 1 := by exact_mod_cast ht
      have e : ((m i : ℕ) : ℤ) • Q (OMA.S_arxiv_1809_02116.generator m i) =
          (((m i : ℕ) : ℤ) * (m i : ℕ) - (t : ℤ) * (2 * (m i : ℕ))) •
            Q (OMA.S_arxiv_1809_02116.generator m i) := by
        congr 1
        linear_combination (-((m i : ℕ) : ℤ)) * hk
      rw [e, sub_smul, h1, mul_smul, h2, smul_zero, sub_zero]
  · intro i j _
    apply hR
    · exact Nat.gcd_pos_of_pos_left _ (hm i)
    have hi : ((m i : ℕ) : ℤ) • QuadraticMap.polar Q (OMA.S_arxiv_1809_02116.generator m i)
        (OMA.S_arxiv_1809_02116.generator m j) = 0 := by
      rw [← QuadraticMap.polar_smul_left, hG1 i, QuadraticMap.polar_zero_left]
    have hj : ((m j : ℕ) : ℤ) • QuadraticMap.polar Q (OMA.S_arxiv_1809_02116.generator m i)
        (OMA.S_arxiv_1809_02116.generator m j) = 0 := by
      rw [← QuadraticMap.polar_smul_right, hG1 j, QuadraticMap.polar_zero_right]
    rw [← natCast_zsmul, Nat.gcd_eq_gcd_ab, add_zsmul, mul_comm ((m i : ℕ) : ℤ), mul_smul, hi,
      smul_zero, zero_add, mul_comm ((m j : ℕ) : ℤ), mul_smul, hj, smul_zero]
  · intro Q' hQ hP
    have hD : ∀ x, (Q - Q') x = Q x - Q' x := fun x => rfl
    have hpolD : ∀ x y, QuadraticMap.polar (Q - Q') x y =
        QuadraticMap.polar Q x y - QuadraticMap.polar Q' x y := by
      intro x y
      simp only [QuadraticMap.polar, hD]
      abel
    have hDe : ∀ i, (Q - Q') (OMA.S_arxiv_1809_02116.generator m i) = 0 := by
      intro i
      rw [hD, hQ i, sub_self]
    have hDp : ∀ i j, QuadraticMap.polar (Q - Q') (OMA.S_arxiv_1809_02116.generator m i)
        (OMA.S_arxiv_1809_02116.generator m j) = 0 := by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · rw [hpolD, hP i j h, sub_self]
      · subst h
        rw [QuadraticMap.polar_self, hDe, smul_zero]
      · rw [QuadraticMap.polar_comm, hpolD, hP j i h, sub_self]
    have hDpol0 : ∀ i (a : ZMod (m i)) j (b : ZMod (m j)),
        QuadraticMap.polar (Q - Q') (Pi.single i a) (Pi.single j b) = 0 := by
      intro i a j b
      rw [hG2 i a, hG2 j b, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hDp,
        smul_zero, smul_zero]
    have hDpolS : ∀ i (a : ZMod (m i)) y,
        QuadraticMap.polar (Q - Q') (Pi.single i a) y = 0 := by
      intro i a y
      have := AddMonoidHom.functions_ext _
        (AddMonoidHom.mk' (fun y => QuadraticMap.polar (Q - Q') (Pi.single i a) y)
          (fun y y' => QuadraticMap.polar_add_right (Q - Q') _ y y')) 0
        (fun j b => hDpol0 i a j b)
      exact DFunLike.congr_fun this y
    have hDpolAll : ∀ x y, QuadraticMap.polar (Q - Q') x y = 0 := by
      intro x y
      have := AddMonoidHom.functions_ext _
        (AddMonoidHom.mk' (fun x => QuadraticMap.polar (Q - Q') x y)
          (fun x x' => QuadraticMap.polar_add_left (Q - Q') x x' y)) 0
        (fun i a => hDpolS i a y)
      exact DFunLike.congr_fun this x
    have hDadd : ∀ x y, (Q - Q') (x + y) = (Q - Q') x + (Q - Q') y := by
      intro x y
      rw [QuadraticMap.map_add (Q - Q') x y, hDpolAll, add_zero]
    have hDzero : ∀ x, (Q - Q') x = 0 := by
      intro x
      have := AddMonoidHom.functions_ext _
        (AddMonoidHom.mk' (fun x => (Q - Q') x) hDadd) 0
        (fun i a => by
          show (Q - Q') (Pi.single i a) = 0
          rw [hG2 i a, QuadraticMap.map_smul, hDe, smul_zero])
      exact DFunLike.congr_fun this x
    exact QuadraticMap.ext fun x => sub_eq_zero.mp ((hD x).symm.trans (hDzero x))

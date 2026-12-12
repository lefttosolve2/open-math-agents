import OMAReductions.R_mo_250128_R1_H2_R1

private def obstructions : List (ℕ × ℕ) :=
  [(19, 5), (19, 13), (43, 8), (43, 34), (71, 23),
   (71, 47), (79, 38), (79, 40), (83, 11), (83, 71),
   (131, 11), (131, 119), (163, 27), (163, 135), (191, 81),
   (191, 109), (199, 19), (199, 30), (199, 59), (199, 139),
   (199, 168), (199, 179), (211, 76), (211, 134), (223, 49),
   (223, 173), (227, 65), (227, 161), (263, 70), (263, 192),
   (311, 83), (311, 227), (331, 7), (331, 77), (331, 253),
   (331, 323)]

private def factor (k : ℕ) : GaussianInt := ⟨1, (k : ℤ) + 1⟩
private def gaussProduct (n : ℕ) : GaussianInt := ∏ k ∈ Finset.range n, factor k

private theorem gaussProduct_succ (n : ℕ) :
    gaussProduct (n + 1) = gaussProduct n * factor n := Finset.prod_range_succ _ _

private def cong (p : ℕ) (z w : GaussianInt) : Prop :=
  (z.re ≡ w.re [ZMOD (p : ℤ)]) ∧ (z.im ≡ w.im [ZMOD (p : ℤ)])

private theorem cong_mul {p : ℕ} {a b c d : GaussianInt}
    (hab : cong p a b) (hcd : cong p c d) : cong p (a * c) (b * d) := by
  rcases hab with ⟨hr, hi⟩
  rcases hcd with ⟨hs, hj⟩
  exact ⟨(hr.mul hs).add ((hi.mul_left (-1)).mul hj), (hr.mul hj).add (hi.mul hs)⟩

private theorem factor_period (p n : ℕ) : cong p (factor (n + p)) (factor n) := by
  constructor
  · exact Int.ModEq.refl _
  · apply Int.modEq_iff_dvd.mpr
    use -1
    change (n : ℤ) + 1 - (((n + p : ℕ) : ℤ) + 1) = _
    push_cast
    ring

private theorem block_period (p : ℕ) (hp : cong p (gaussProduct p) 2) (n : ℕ) :
    cong p (gaussProduct (n + p)) (2 * gaussProduct n) := by
  induction n with
  | zero => simpa [gaussProduct] using hp
  | succ n ih =>
    rw [show n + 1 + p = n + p + 1 by omega, gaussProduct_succ (n + p),
      gaussProduct_succ n, ← mul_assoc]
    exact cong_mul ih (factor_period p n)

private def vanishesOnlyRe (p : ℕ) (z : GaussianInt) : Prop :=
  (p : ℤ) ∣ z.re ∧ ¬ (p : ℤ) ∣ z.im

private theorem obstruction_period (p : ℕ) (hp : p.Prime) (hp2 : ¬ (p : ℤ) ∣ 2)
    (hblock : cong p (gaussProduct p) 2) (n : ℕ)
    (hr : vanishesOnlyRe p (gaussProduct (n % p))) : vanishesOnlyRe p (gaussProduct n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < p
    · rwa [Nat.mod_eq_of_lt h] at hr
    · have hlt : n - p < n := by have := hp.pos; omega
      have hmod : (n - p) % p = n % p := by
        conv_rhs => rw [show n = n - p + p by omega]
        exact (Nat.add_mod_right _ _).symm
      have hprev := ih (n - p) hlt (by rwa [hmod])
      have hstep := block_period p hblock (n - p)
      rw [show n - p + p = n by omega] at hstep
      have hz : (2 : GaussianInt) = Int.cast 2 := by norm_num
      rw [hz] at hstep
      have hre := hstep.1
      have him := hstep.2
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
        mul_zero, zero_mul, add_zero] at hre him
      refine ⟨Int.modEq_zero_iff_dvd.mp (hre.trans ?_), ?_⟩
      · simpa using (Int.modEq_zero_iff_dvd.mpr hprev.1).mul_left 2
      · intro hdvd
        have hprod := Int.modEq_zero_iff_dvd.mp
          (him.symm.trans (Int.modEq_zero_iff_dvd.mpr hdvd))
        exact (Int.Prime.dvd_mul' hp hprod).elim hp2 hprev.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem check_residue (p r : ℕ) (h : (p, r) ∈ obstructions) :
    p.Prime ∧ (¬ (p : ℤ) ∣ 2) ∧ cong p (gaussProduct p) 2 ∧
      vanishesOnlyRe p (gaussProduct r) := by
  simp only [obstructions, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    refine ⟨by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

theorem OMA.solution : OMA.R_mo_250128_R1_H2_R1.H1 := by
  dsimp only [OMA.R_mo_250128_R1_H2_R1.H1]
  intro n hn
  obtain ⟨⟨p, r⟩, hm, hr⟩ := hn
  obtain ⟨hp, hp2, hblock, hres⟩ := check_residue p r hm
  obtain ⟨hre, him⟩ := obstruction_period p hp hp2 hblock n (by simpa only [hr] using hres)
  exact fun hdvd => him (hre.trans hdvd)

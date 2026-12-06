import OMAReductions.R_arxiv_2011_07386_R1

namespace OMA.S_arxiv_2011_07386

/-- A prime dividing a nonzero rational integer divides a rational prime factor. -/
theorem prime_dvd {z : ℤ√2} (hz : Prime z) (n : ℕ)
    (hn : n ≠ 0) (hd : z ∣ (n : ℤ√2)) : ∃ q : ℕ, q.Prime ∧ z ∣ (q : ℤ√2) := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => exact (hz.not_isUnit (isUnit_of_dvd_one (by simpa using hd))).elim
  | prime p hp => exact ⟨p,hp,hd⟩
  | mul a b ia ib =>
    push_cast at hd
    rcases hz.dvd_or_dvd hd with ha | hb
    · exact ia (left_ne_zero_of_mul hn) ha
    · exact ib (right_ne_zero_of_mul hn) hb

/-- A prime on a split congruence line has absolute norm at most the square of its modulus. -/
theorem norm_bound {z : ℤ√2} (hz : Prime z) {p : ℕ} (hp : p.Prime)
    {r : ℤ} (hr : r ^ 2 ≡ 2 [ZMOD (p : ℤ)])
    (hd : (p : ℤ) ∣ z.re + r * z.im) : z.norm.natAbs ≤ p ^ 2 := by
  by_cases hn : z.norm.natAbs = 0
  · simp [hn]
  have hdn : z ∣ (z.norm : ℤ√2) := ⟨star z, Zsqrtd.norm_eq_mul_conj z⟩
  have hdabs : z ∣ (z.norm.natAbs : ℤ√2) := by
    rcases le_or_gt 0 z.norm with hp | hm
    · rwa [← Int.cast_natCast, Int.natAbs_of_nonneg hp]
    · rwa [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hm.le, Int.cast_neg, dvd_neg]
  obtain ⟨q,hq,w,hw⟩ := prime_dvd hz _ hn hdabs
  have hroot : (r : ZMod p) * r = ((2 : ℤ) : ZMod p) := by
    simpa [pow_two] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr hr
  let φ : ℤ√2 →+* ZMod p := Zsqrtd.lift ⟨(r : ZMod p), hroot⟩
  have hφ : φ z = 0 := by
    simpa [φ,mul_comm] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have hpq : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp (by
    simpa [hφ] using congrArg φ hw)
  obtain rfl : p = q := (Nat.dvd_prime hq).mp hpq |>.resolve_left hp.ne_one
  have hdvd : z.norm.natAbs ∣ p ^ 2 := by
    refine ⟨w.norm.natAbs, ?_⟩
    simpa [pow_two,Int.natAbs_mul] using congrArg (fun x : ℤ√2 => x.norm.natAbs) hw
  exact Nat.le_of_dvd (pow_pos hq.pos _) hdvd

end OMA.S_arxiv_2011_07386

theorem OMA.solution : OMA.R_arxiv_2011_07386_R1.H2 := by
  intro z p r hz hp hr hd
  exact OMA.S_arxiv_2011_07386.norm_bound hz hp (Int.modEq_iff_dvd.mpr hr).symm hd

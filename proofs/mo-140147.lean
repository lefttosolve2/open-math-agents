import OMAStatements.S_mo_140147
open OMA.S_mo_140147

def omaGaussianNorm : GaussianInt →* ℕ where
  toFun z := z.norm.natAbs
  map_one' := by rw [Zsqrtd.norm_one, Int.natAbs_one]
  map_mul' x y := by rw [Zsqrtd.norm_mul, Int.natAbs_mul]

lemma omaGaussianNorm_cast (n : ℕ) : omaGaussianNorm (n : GaussianInt) = n ^ 2 := by
  change ((n : GaussianInt).norm).natAbs = n ^ 2
  rw [← Int.cast_natCast, Zsqrtd.norm_intCast, Int.natAbs_mul, Int.natAbs_natCast, pow_two]

lemma omaGaussianNorm_ne_one {z : GaussianInt} (hz : Prime z) :
    omaGaussianNorm z ≠ 1 := by
  intro h
  have hn := Int.natAbs_of_nonneg (GaussianInt.norm_nonneg z)
  change z.norm.natAbs = 1 at h
  rw [h] at hn
  have he : z * star z = 1 := by
    rw [← Zsqrtd.norm_eq_mul_conj, ← hn]
    norm_num
  apply hz.not_isUnit
  exact ⟨⟨z, star z, he, by simpa [mul_comm] using he⟩, rfl⟩

lemma omaGaussian_dvd_nat_prime {z : GaussianInt} (hz : Prime z) :
    ∀ n : ℕ, 0 < n → z ∣ (n : GaussianInt) →
      ∃ p : ℕ, Nat.Prime p ∧ z ∣ (p : GaussianInt) := by
  intro n
  induction n using Nat.recOnMul with
  | zero => omega
  | one =>
      intro _ hd
      exact False.elim (hz.not_dvd_one (by simpa using hd))
  | prime p hp =>
      intro _ hd
      exact ⟨p, hp, hd⟩
  | mul a b ha hb =>
      intro hab hd
      rw [Nat.cast_mul] at hd
      rcases hz.dvd_mul.mp hd with hd | hd
      · exact ha (Nat.pos_of_ne_zero (by rintro rfl; simp at hab)) hd
      · exact hb (Nat.pos_of_ne_zero (by rintro rfl; simp at hab)) hd

lemma omaGaussianNorm_prime {a b : ℤ} (hc : IsCoprime a b)
    {z : GaussianInt} (hz : Prime z) (hd : z ∣ (⟨a, b⟩ : GaussianInt)) :
    Nat.Prime (omaGaussianNorm z) := by
  have hpos : 0 < z.norm.natAbs :=
    Int.natAbs_pos.mpr (fun h => hz.ne_zero (GaussianInt.norm_eq_zero.mp h))
  have hd' : z ∣ (z.norm.natAbs : GaussianInt) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (GaussianInt.norm_nonneg z),
      Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  obtain ⟨p, hp, hpz⟩ := omaGaussian_dvd_nat_prime hz _ hpos hd'
  have hn := map_dvd omaGaussianNorm hpz
  rw [omaGaussianNorm_cast] at hn
  obtain ⟨k, hk, hnk⟩ := (Nat.dvd_prime_pow hp).mp hn
  interval_cases k
  · exact (omaGaussianNorm_ne_one hz (by simpa using hnk)).elim
  · rw [hnk, pow_one]
    exact hp
  · exfalso
    obtain ⟨w, hw⟩ := hpz
    have hw' := congrArg omaGaussianNorm hw
    rw [omaGaussianNorm_cast, map_mul, hnk] at hw'
    have hwu : omaGaussianNorm w = 1 := by
      apply Nat.mul_left_cancel (pow_pos hp.pos 2)
      simpa only [mul_one] using hw'.symm
    have hn' := Int.natAbs_of_nonneg (GaussianInt.norm_nonneg w)
    change w.norm.natAbs = 1 at hwu
    rw [hwu] at hn'
    have he : w * star w = 1 := by
      rw [← Zsqrtd.norm_eq_mul_conj, ← hn']
      norm_num
    have hback : (p : GaussianInt) ∣ z :=
      ⟨star w, by rw [hw, mul_assoc, he, mul_one]⟩
    obtain ⟨q, hq⟩ := hback.trans hd
    have hr := congrArg Zsqrtd.re hq
    have hi := congrArg Zsqrtd.im hq
    have ha : a = (p : ℤ) * q.re := by
      simpa [Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast] using hr
    have hb : b = (p : ℤ) * q.im := by
      simpa [Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast] using hi
    have hu := hc.isUnit_of_dvd' (show (p : ℤ) ∣ a from ⟨q.re, ha⟩)
      (show (p : ℤ) ∣ b from ⟨q.im, hb⟩)
    exact hp.ne_one (by simpa using Int.isUnit_iff_natAbs_eq.mp hu)

lemma omaGaussian_norm_formula (z : GaussianInt) :
    z.norm = z.re ^ 2 + z.im ^ 2 := by
  change z.re * z.re - (-1 : ℤ) * z.im * z.im = _
  ring

lemma omaGaussian_sum_sq_mod (x y : ℤ) :
    (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  have hx0 := Int.emod_nonneg x (by decide : (4 : ℤ) ≠ 0)
  have hy0 := Int.emod_nonneg y (by decide : (4 : ℤ) ≠ 0)
  have hx4 := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 4)
  have hy4 := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 4)
  rw [pow_two, pow_two, Int.add_emod, Int.mul_emod x x, Int.mul_emod y y]
  interval_cases x % 4 <;> interval_cases y % 4 <;> norm_num

lemma omaGaussianNorm_mod (z : GaussianInt) (hp : Nat.Prime (omaGaussianNorm z)) :
    omaGaussianNorm z = 2 ∨ omaGaussianNorm z % 4 = 1 := by
  rcases hp.eq_two_or_odd with h | h
  · exact Or.inl h
  · right
    have hn : (omaGaussianNorm z : ℤ) = z.re ^ 2 + z.im ^ 2 := by
      exact (Int.natAbs_of_nonneg (GaussianInt.norm_nonneg z)).trans (omaGaussian_norm_formula z)
    have hm : omaGaussianNorm z % 4 ≠ 3 := by
      intro he
      have hh := congrArg (fun n : ℕ => (n : ℤ)) he
      rw [Int.natCast_mod, hn] at hh
      exact omaGaussian_sum_sq_mod _ _ hh
    omega

theorem OMA.solution : type_of% @OMA.S_mo_140147.main := by
  intro a b hab hn
  let g : GaussianInt := ⟨a, b⟩
  have hg : g.norm = a ^ 2 + b ^ 2 := omaGaussian_norm_formula g
  have hg0 : g ≠ 0 := by
    intro he
    rw [← hg, he, Zsqrtd.norm_zero] at hn
    omega
  have hc : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr hab
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨f, hf, he⟩ := UniqueFactorizationMonoid.exists_prime_factors g hg0
    refine ⟨f.toList, ?_, ?_⟩
    · intro z hz
      exact hf z (by simpa using hz)
    · simpa using he.symm
  · intro f hf he
    constructor
    · intro p hp
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
      have hprime := omaGaussianNorm_prime hc (hf z hz) ((List.dvd_prod hz).trans he.symm.dvd)
      exact ⟨hprime, omaGaussianNorm_mod z hprime⟩
    · change (f.map omaGaussianNorm).prod = _
      rw [List.prod_hom]
      have h : omaGaussianNorm f.prod = omaGaussianNorm g :=
        Nat.dvd_antisymm (map_dvd omaGaussianNorm he.symm.dvd) (map_dvd omaGaussianNorm he.dvd)
      exact h.trans (congrArg Int.natAbs hg)
  · have hc' : IsCoprime b (a ^ 2 + b ^ 2) := by
      simpa [pow_two] using (hc.pow_left (m := 2)).symm.add_mul_left_right b
    refine ⟨hc', ?_⟩
    let n := (a ^ 2 + b ^ 2).natAbs
    have hn' : (n : ℤ) = a ^ 2 + b ^ 2 :=
      Int.natAbs_of_nonneg (by positivity)
    have hzero : ((a ^ 2 + b ^ 2 : ℤ) : ZMod n) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by rw [hn'])
    have hu : IsUnit (b : ZMod n) := by
      apply isCoprime_zero_right.mp
      have hm := hc'.map (Int.castRingHom (ZMod n))
      change IsCoprime (b : ZMod n) ((a ^ 2 + b ^ 2 : ℤ) : ZMod n) at hm
      rwa [hzero] at hm
    have hsum : (a : ZMod n) ^ 2 + (b : ZMod n) ^ 2 = 0 := by
      simpa only [Int.cast_add, Int.cast_pow] using hzero
    have ha : (a : ZMod n) ^ 2 = -((b : ZMod n) ^ 2) := eq_neg_of_add_eq_zero_left hsum
    change ((a : ZMod n) * (b : ZMod n)⁻¹) ^ 2 = -1
    rw [mul_pow, ha, neg_mul, ← mul_pow, ZMod.mul_inv_of_unit _ hu, one_pow]

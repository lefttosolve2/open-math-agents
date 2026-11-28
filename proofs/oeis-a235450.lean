import OMAStatements.S_oeis_a235450

/-!
Proof of the strong divisibility property stated for OEIS A235450.
For n > 0 a natural number d divides a(n) exactly when d divides alpha^n - 1 in Z[sqrt 3], where
alpha = 2 + 3 sqrt 3. In the quotient ring modulo d, alpha^n = 1 and alpha^m = 1 give
alpha^gcd(n,m) = 1, which is the gcd law.
-/

namespace OMAx

abbrev α : Zsqrtd 3 := ⟨2, 3⟩

theorem natCast_dvd_iff (d : ℕ) (z : Zsqrtd 3) :
    (d : Zsqrtd 3) ∣ z ↔ d ∣ Int.gcd z.re z.im := by
  have h : ((d : ℤ) : Zsqrtd 3) = (d : Zsqrtd 3) := Int.cast_natCast d
  rw [← h, Zsqrtd.intCast_dvd, Int.gcd_eq_natAbs_gcd_natAbs]
  constructor
  · rintro ⟨h1, h2⟩
    exact Nat.dvd_gcd (Int.natCast_dvd.mp h1) (Int.natCast_dvd.mp h2)
  · intro hd
    exact ⟨Int.natCast_dvd.mpr (hd.trans (Nat.gcd_dvd_left _ _)),
      Int.natCast_dvd.mpr (hd.trans (Nat.gcd_dvd_right _ _))⟩

theorem ne_zero (n : ℕ) (hn : 0 < n) : α ^ n - 1 ≠ 0 := by
  intro h
  have h1 : α ^ n = 1 := sub_eq_zero.mp h
  have h2 := congrArg Zsqrtd.normMonoidHom h1
  rw [map_pow, map_one] at h2
  have h3 : Zsqrtd.normMonoidHom α = -23 := by
    show Zsqrtd.norm α = -23
    rw [Zsqrtd.norm_def]; norm_num
  rw [h3] at h2
  have h4 := congrArg Int.natAbs h2
  rw [Int.natAbs_pow] at h4
  norm_num at h4
  omega

theorem dvd_a_iff (n : ℕ) (hn : 0 < n) (d : ℕ) :
    d ∣ OMA.S_oeis_a235450.a n ↔ (d : Zsqrtd 3) ∣ α ^ n - 1 := by
  have hg := (Zsqrtd.gcd_pos_iff (α ^ n - 1)).mpr (ne_zero n hn)
  set g := Int.gcd (α ^ n - 1).re (α ^ n - 1).im with hgdef
  have hS : {d : ℕ | (d : Zsqrtd 3) ∣ (⟨2, 3⟩ : Zsqrtd 3) ^ n - 1} = {d : ℕ | d ∣ g} := by
    ext e
    exact natCast_dvd_iff e _
  have ha : OMA.S_oeis_a235450.a n = g := by
    unfold OMA.S_oeis_a235450.a
    rw [hS]
    apply le_antisymm
    · exact csSup_le ⟨1, one_dvd g⟩ (fun e he => Nat.le_of_dvd hg he)
    · exact le_csSup ⟨g, fun e he => Nat.le_of_dvd hg he⟩ (dvd_refl g)
  rw [ha, natCast_dvd_iff]

theorem key (n m d : ℕ) :
    ((d : Zsqrtd 3) ∣ α ^ n - 1 ∧ (d : Zsqrtd 3) ∣ α ^ m - 1) ↔
      (d : Zsqrtd 3) ∣ α ^ (Nat.gcd n m) - 1 := by
  have e : ∀ k : ℕ, (d : Zsqrtd 3) ∣ α ^ k - 1 ↔
      (Ideal.Quotient.mk (Ideal.span {(d : Zsqrtd 3)}) α) ^ k = 1 := by
    intro k
    rw [← map_pow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {(d : Zsqrtd 3)})),
      ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rw [e, e, e, pow_gcd_eq_one]

end OMAx

theorem OMA.solution : type_of% @OMA.S_oeis_a235450.main := by
  intro n m hn hm
  have hg : 0 < Nat.gcd n m := Nat.gcd_pos_of_pos_left m hn
  apply Nat.dvd_antisymm
  · rw [OMAx.dvd_a_iff _ hg, ← OMAx.key, ← OMAx.dvd_a_iff _ hn, ← OMAx.dvd_a_iff _ hm]
    exact ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
  · have h1 := (OMAx.dvd_a_iff _ hg _).mp (dvd_refl _)
    rw [← OMAx.key] at h1
    exact Nat.dvd_gcd ((OMAx.dvd_a_iff _ hn _).mpr h1.1) ((OMAx.dvd_a_iff _ hm _).mpr h1.2)

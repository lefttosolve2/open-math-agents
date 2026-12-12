import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-! Recover the only possible lift on a primitive half-power ray and refine
the three residue-field tests by a necessary condition modulo prime powers. -/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1

def H1 : Prop := ∀ (p k a b c i j r : ℕ), p.Prime → p ∣ a →
    a.Coprime b → a.Coprime c → k + 1 ≤ i → j.Coprime p → p ^ k ∣ r →
    a ^ i + b ^ j = c ^ r → b ^ (p - 1) ≡ 1 [MOD p ^ (k + 1)]

def H2 : Prop := ∀ a b c i j r : ℕ, 0 < a → 0 < b → a.Coprime c →
    (∃ x : ℕ, a ^ i = x ^ 4) → (∃ z : ℕ, c ^ r = z ^ 4) →
    (∃ p k : ℕ, p.Prime ∧ b = p ^ k) → a ^ i + b ^ j ≠ c ^ r

/-- On a reduced ray m/n, the two input marks determine the bases by
integer roots. The remaining question is the failure of exactness of the
output root on rays satisfying all of the necessary local tests. -/
def H3 : Prop := ∀ (m n i j r : ℕ),
    let a := Nat.nthRoot (i / 2) m
    let b := Nat.nthRoot (j / 2) n
    let c := Nat.nthRoot r (a ^ i + b ^ j)
    let d := a ^ (i % 2)
    let e := b ^ (j % 2)
    let f := c ^ (r % 2)
    0 < m → 0 < n → m.Coprime n →
    (i = 4 ∨ (i.Prime ∧ Odd i)) → (j = 4 ∨ (j.Prime ∧ Odd j)) →
    (r = 4 ∨ (r.Prime ∧ Odd r)) → i < j →
    a ^ (i / 2) = m → b ^ (j / 2) = n →
    (a.Coprime c ∧ b.Coprime c) → (2 ≤ c ∧ 2 ≤ max a b) →
    ((j = 4 → i = 3) ∧ (i = 4 → j.Prime ∧ 5 ≤ j)) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨
      (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → (i = 4 → b % 8 = 7) ∧ (j = 4 → a % 8 = 7) ∧
      (Odd i → Odd j → 8 ∣ a + b)) →
    (r = 4 → (Even a → Odd j → b % 8 = 1) ∧ (Even b → Odd i → a % 8 = 1)) →
    (d ≠ 1 ∨ e ≠ 1 ∨ f ≠ 1) →
    (∀ p : ℕ, p.Prime →
      (p ∣ m → IsSquare ((e : ZMod p) * (f : ZMod p))) ∧
      (p ∣ n → IsSquare ((d : ZMod p) * (f : ZMod p))) ∧
      (p ∣ c ^ (r / 2) → IsSquare (-((d : ZMod p) * (e : ZMod p))))) →
    (∀ p k : ℕ, p.Prime → p ^ k ∣ r →
      (p ∣ a → k + 1 ≤ i → j.Coprime p → b ^ (p - 1) ≡ 1 [MOD p ^ (k + 1)]) ∧
      (p ∣ b → k + 1 ≤ j → i.Coprime p → a ^ (p - 1) ≡ 1 [MOD p ^ (k + 1)])) →
    ((∃ z : ℕ, c ^ r = z ^ 4) →
      ((∃ x : ℕ, a ^ i = x ^ 4) → ¬ ∃ p k : ℕ, p.Prime ∧ b = p ^ k) ∧
      ((∃ y : ℕ, b ^ j = y ^ 4) → ¬ ∃ p k : ℕ, p.Prime ∧ a = p ^ k)) →
    c ^ r ≠ a ^ i + b ^ j

private theorem reduced_natural_fraction {s t : ℕ} (ht : 0 < t) (hst : s.Coprime t) :
    ((s : ℚ) / t).num.natAbs = s ∧ ((s : ℚ) / t).den = t := by
  have hn := Rat.num_div_eq_of_coprime (a := (s : ℤ)) (b := (t : ℤ))
    (by exact_mod_cast ht) (by simpa using hst)
  have hd := Rat.den_div_eq_of_coprime (a := (s : ℤ)) (b := (t : ℤ))
    (by exact_mod_cast ht) (by simpa using hst)
  simp only [Int.cast_natCast] at hn hd
  exact ⟨by rw [hn]; rfl, Int.ofNat_inj.mp hd⟩

/-- The angular coordinate in the conic recovers both entire input marks. -/
theorem halfpower_ray_recovers_marks {a b m n i j : ℕ}
    (hb : 0 < b) (hn : 0 < n) (hab : a.Coprime b) (hmn : m.Coprime n)
    (hray : ((a ^ (i / 2) : ℕ) : ℚ) / (b ^ (j / 2) : ℕ) = (m : ℚ) / n) :
    a ^ (i / 2) = m ∧ b ^ (j / 2) = n := by
  have left := reduced_natural_fraction (Nat.pow_pos hb)
    ((hab.pow_left (i / 2)).pow_right (j / 2))
  have right := reduced_natural_fraction hn hmn
  rw [hray] at left
  exact ⟨left.1.symm.trans right.1, left.2.symm.trans right.2⟩

/-- Fix a positive reduced angular coordinate m/n and a signature. The
three integer roots are necessary and sufficient. Primitivity fixes the
scale and makes the recovered three bases unique. -/
theorem primitive_halfpower_ray_iff {m n i j r : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hmn : m.Coprime n)
    (hi : 0 < i / 2) (hj : 0 < j / 2) (hr : 0 < r) :
    let a := Nat.nthRoot (i / 2) m
    let b := Nat.nthRoot (j / 2) n
    let c := Nat.nthRoot r (a ^ i + b ^ j)
    (∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ A.Coprime B ∧
      A ^ i + B ^ j = C ^ r ∧
      ((A ^ (i / 2) : ℕ) : ℚ) / (B ^ (j / 2) : ℕ) = (m : ℚ) / n) ↔
    a ^ (i / 2) = m ∧ b ^ (j / 2) = n ∧ c ^ r = a ^ i + b ^ j := by
  dsimp only
  constructor
  · rintro ⟨A, B, C, _, hB, _, hcop, heq, hdir⟩
    obtain ⟨hAmark, hBmark⟩ := halfpower_ray_recovers_marks hB hn hcop hmn hdir
    subst m
    subst n
    simp [Nat.nthRoot_pow hi.ne', Nat.nthRoot_pow hj.ne', heq, Nat.nthRoot_pow hr.ne']
  · rintro ⟨hA, hB, hC⟩
    let a := Nat.nthRoot (i / 2) m
    let b := Nat.nthRoot (j / 2) n
    let c := Nat.nthRoot r (a ^ i + b ^ j)
    change a ^ (i / 2) = m at hA
    change b ^ (j / 2) = n at hB
    change c ^ r = a ^ i + b ^ j at hC
    have ha : 0 < a := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz, hi.ne'] at hA; omega
    have hb : 0 < b := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz, hj.ne'] at hB; omega
    have hc : 0 < c := by
      by_contra! hz
      have ha' := Nat.pow_pos (n := i) ha
      simp [Nat.eq_zero_of_le_zero hz, hr.ne'] at hC
      omega
    have hcop : a.Coprime b := by
      rw [← hA, ← hB, Nat.coprime_pow_left_iff hi, Nat.coprime_pow_right_iff hj] at hmn
      exact hmn
    exact ⟨a, b, c, ha, hb, hc, hcop, hC.symm, by rw [hA, hB]⟩

/-- A single primitive marked lift determines all bases on a fixed ray. -/
theorem unique_primitive_halfpower_ray {a b c A B C i j r : ℕ}
    (hb : 0 < b) (hB : 0 < B) (hab : a.Coprime b) (hAB : A.Coprime B)
    (hi : 0 < i / 2) (hj : 0 < j / 2) (hr : 0 < r)
    (h : a ^ i + b ^ j = c ^ r) (h' : A ^ i + B ^ j = C ^ r)
    (hdir : ((a ^ (i / 2) : ℕ) : ℚ) / (b ^ (j / 2) : ℕ) =
      ((A ^ (i / 2) : ℕ) : ℚ) / (B ^ (j / 2) : ℕ)) :
    a = A ∧ b = B ∧ c = C := by
  obtain ⟨h₁, h₂⟩ := halfpower_ray_recovers_marks hb (Nat.pow_pos hB) hab
    ((hAB.pow_left (i / 2)).pow_right (j / 2)) hdir
  have ha' : a = A := by
    simpa [Nat.nthRoot_pow hi.ne'] using congrArg (Nat.nthRoot (i / 2)) h₁
  have hb' : b = B := by
    simpa [Nat.nthRoot_pow hj.ne'] using congrArg (Nat.nthRoot (j / 2)) h₂
  subst A
  subst B
  refine ⟨rfl, rfl, ?_⟩
  simpa [Nat.nthRoot_pow hr.ne'] using congrArg (Nat.nthRoot r) (h.symm.trans h')

/-- If a prime divides the reduced angular denominator exactly once, the
ray contains no primitive H2 point. In the ordered normalized signatures,
the second exponent is at least four. -/
theorem simple_factor_excludes_halfpower_ray {a b m n i j ℓ : ℕ}
    (hb : 0 < b) (hn : 0 < n) (hab : a.Coprime b) (hmn : m.Coprime n)
    (hj : 4 ≤ j) (hs : n.factorization ℓ = 1) :
    ((a ^ (i / 2) : ℕ) : ℚ) / (b ^ (j / 2) : ℕ) ≠ (m : ℚ) / n := by
  intro h
  have hden := (halfpower_ray_recovers_marks hb hn hab hmn h).2
  rw [← hden, Nat.factorization_pow] at hs
  have hmul : (j / 2) * b.factorization ℓ = 1 := by simpa using hs
  have hj' : 2 ≤ j / 2 := by omega
  have heq := Nat.eq_one_of_mul_eq_one_right hmul
  omega

private theorem rat_of_nonnegative_coordinates (x : ℚ) (hx : 0 ≤ x) :
    ((x.num.natAbs : ℕ) : ℚ) / x.den = x := by
  have hsign : 0 ≤ x.num := Rat.num_nonneg.mpr hx
  have hi : ((x.num.natAbs : ℕ) : ℤ) = x.num := by omega
  have hc : ((x.num.natAbs : ℕ) : ℚ) = x.num := by
    simpa only [Int.cast_natCast] using congrArg (fun n : ℤ => (n : ℚ)) hi
  rw [hc, Rat.num_div_den]

/-- An intrinsic point test on a fixed labelled conic. Each rational
coordinate is in canonical reduced form. The three candidate bases depend
only on its numerators and common denominator, even for the coefficient-one
fourth-power label. All tests on the right concern explicit integers. -/
theorem marked_rational_point_iff {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (d e f i j r : ℕ) (hi : 0 < i / 2) (hj : 0 < j / 2) (hr : 0 < r / 2) :
    let a := Nat.nthRoot (i / 2) x.num.natAbs
    let b := Nat.nthRoot (j / 2) y.num.natAbs
    let c := Nat.nthRoot (r / 2) x.den
    (∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ A.Coprime B ∧ A.Coprime C ∧ B.Coprime C ∧
      d = A ^ (i % 2) ∧ e = B ^ (j % 2) ∧ f = C ^ (r % 2) ∧ A ^ i + B ^ j = C ^ r ∧
      ((A ^ (i / 2) : ℕ) : ℚ) / (C ^ (r / 2) : ℕ) = x ∧
      ((B ^ (j / 2) : ℕ) : ℚ) / (C ^ (r / 2) : ℕ) = y) ↔
    x.den = y.den ∧ a ^ (i / 2) = x.num.natAbs ∧ b ^ (j / 2) = y.num.natAbs ∧
    c ^ (r / 2) = x.den ∧ a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
    d = a ^ (i % 2) ∧ e = b ^ (j % 2) ∧ f = c ^ (r % 2) ∧ a ^ i + b ^ j = c ^ r := by
  dsimp only
  constructor
  · rintro ⟨A,B,C,_,_,hC,hab,hac,hbc,hd,he,hf,heq,hx',hy'⟩
    have first := reduced_natural_fraction (Nat.pow_pos hC)
      ((hac.pow_left (i / 2)).pow_right (r / 2))
    have second := reduced_natural_fraction (Nat.pow_pos hC)
      ((hbc.pow_left (j / 2)).pow_right (r / 2))
    rw [hx'] at first
    rw [hy'] at second
    simp only [first.1, second.1, first.2, second.2, Nat.nthRoot_pow hi.ne',
      Nat.nthRoot_pow hj.ne', Nat.nthRoot_pow hr.ne', true_and]
    exact ⟨hab, hac, hbc, hd, he, hf, heq⟩
  · let a := Nat.nthRoot (i / 2) x.num.natAbs
    let b := Nat.nthRoot (j / 2) y.num.natAbs
    let c := Nat.nthRoot (r / 2) x.den
    rintro ⟨hxy,ham,hbm,hcm,hab,hac,hbc,hd,he,hf,heq⟩
    change a ^ (i / 2) = x.num.natAbs at ham
    change b ^ (j / 2) = y.num.natAbs at hbm
    change c ^ (r / 2) = x.den at hcm
    have positive_base (z k v : ℕ) (hk : 0 < k) (hv : v ≠ 0) (hh : z ^ k = v) : 0 < z := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h, hk.ne'] at hh
      exact hv hh.symm
    have hxnum : x.num.natAbs ≠ 0 := by
      intro h
      have hh := rat_of_nonnegative_coordinates x hx.le
      simp [h] at hh
      linarith
    have hynum : y.num.natAbs ≠ 0 := by
      intro h
      have hh := rat_of_nonnegative_coordinates y hy.le
      simp [h] at hh
      linarith
    refine ⟨a,b,c, positive_base _ _ _ hi hxnum ham, positive_base _ _ _ hj hynum hbm,
      positive_base _ _ _ hr x.den_ne_zero hcm, hab,hac,hbc,hd,he,hf,heq,?_,?_⟩
    · rw [ham,hcm]
      exact rat_of_nonnegative_coordinates x hx.le
    · rw [hbm,hcm,hxy]
      exact rat_of_nonnegative_coordinates y hy.le

private theorem layer_power_parity (a k : ℕ) :
    a ^ k = a ^ (k % 2) * (a ^ (k / 2)) ^ 2 := by
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

/-- On the given conic there is no further Diophantine equation to check
at a specified rational point: reduced denominators, exact integer roots,
coprimalities and the three coefficient labels are necessary and sufficient. -/
theorem marked_point_on_given_conic_iff {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (d e f i j r : ℕ) (hi : 0 < i / 2) (hj : 0 < j / 2) (hr : 0 < r / 2)
    (onConic : (d : ℚ) * x ^ 2 + (e : ℚ) * y ^ 2 = f) :
    let a := Nat.nthRoot (i / 2) x.num.natAbs
    let b := Nat.nthRoot (j / 2) y.num.natAbs
    let c := Nat.nthRoot (r / 2) x.den
    (∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ A.Coprime B ∧ A.Coprime C ∧ B.Coprime C ∧
      d = A ^ (i % 2) ∧ e = B ^ (j % 2) ∧ f = C ^ (r % 2) ∧ A ^ i + B ^ j = C ^ r ∧
      ((A ^ (i / 2) : ℕ) : ℚ) / (C ^ (r / 2) : ℕ) = x ∧
      ((B ^ (j / 2) : ℕ) : ℚ) / (C ^ (r / 2) : ℕ) = y) ↔
    x.den = y.den ∧ a ^ (i / 2) = x.num.natAbs ∧ b ^ (j / 2) = y.num.natAbs ∧
    c ^ (r / 2) = x.den ∧ a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
    d = a ^ (i % 2) ∧ e = b ^ (j % 2) ∧ f = c ^ (r % 2) := by
  dsimp only
  have previous := marked_rational_point_iff hx hy d e f i j r hi hj hr
  dsimp only at previous
  rw [previous]
  constructor
  · rintro ⟨hw,hu,hv,hz,hab,hac,hbc,hd,he,hf,_⟩
    exact ⟨hw,hu,hv,hz,hab,hac,hbc,hd,he,hf⟩
  · rintro ⟨hw,hu,hv,hz,hab,hac,hbc,hd,he,hf⟩
    refine ⟨hw,hu,hv,hz,hab,hac,hbc,hd,he,hf,?_⟩
    have hx' := rat_of_nonnegative_coordinates x hx.le
    have hy' := rat_of_nonnegative_coordinates y hy.le
    rw [← hw] at hy'
    have hc := onConic
    rw [← hx', ← hy'] at hc
    have hn : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    field_simp [hn] at hc
    have hnat : d * x.num.natAbs ^ 2 + e * y.num.natAbs ^ 2 = f * x.den ^ 2 := by
      rw [Nat.mul_comm f]
      exact_mod_cast hc
    rw [layer_power_parity _ i, layer_power_parity _ j, layer_power_parity _ r]
    rw [← hd, ← he, ← hf, hu, hv, hz]
    exact hnat

lemma invert_mark {k d u : ℕ}
    (h : (k = 4 ∧ d = 1 ∧ ∃ t : ℕ, u = t ^ 2) ∨
      (k.Prime ∧ Odd k ∧ u = d ^ (k / 2))) :
    let a := if k = 4 then Nat.sqrt u else d
    0 < k / 2 ∧ (k = 4 ∨ (k.Prime ∧ Odd k)) ∧
      a ^ (k % 2) = d ∧ a ^ (k / 2) = u := by
  rcases h with ⟨rfl, rfl, t, rfl⟩ | ⟨hp, ho, rfl⟩
  · simp
  · have h4 : k ≠ 4 := by intro h; subst k; norm_num at hp
    have h2 := hp.two_le
    simp only [if_neg h4, Nat.odd_iff.mp ho, pow_one]
    exact ⟨by omega, Or.inr ⟨hp, ho⟩, by simp, by simp⟩

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2.H2 := by
  intro lift chords exclude
  dsimp only [OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2.H2]
  intro d e f u v w i j r hd he hf hu hv hw huv hij mi mj mr
    hcop hsize horder hpar hce hrf htwist hlocal hcone
  let a := if i = 4 then Nat.sqrt u else d
  let b := if j = 4 then Nat.sqrt v else e
  let c := if r = 4 then Nat.sqrt w else f
  obtain ⟨hi, hsi, hda, hua⟩ := invert_mark mi
  obtain ⟨hj, hsj, heb, hvb⟩ := invert_mark mj
  obtain ⟨hr, hsr, hfc, hwc⟩ := invert_mark mr
  change a ^ (i % 2) = d at hda
  change a ^ (i / 2) = u at hua
  change b ^ (j % 2) = e at heb
  change b ^ (j / 2) = v at hvb
  change c ^ (r % 2) = f at hfc
  change c ^ (r / 2) = w at hwc
  change a.Coprime c ∧ b.Coprime c at hcop
  have hwq : (w : ℚ) ≠ 0 := by positivity
  have hq : (d : ℚ) * (u : ℚ) ^ 2 + (e : ℚ) * (v : ℚ) ^ 2 = (f : ℚ) * (w : ℚ) ^ 2 := by
    field_simp [hwq] at hcone
    linarith
  have hnat : d * u ^ 2 + e * v ^ 2 = f * w ^ 2 := by exact_mod_cast hq
  have eqn : a ^ i + b ^ j = c ^ r := by
    rw [OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2.split_power a i,
        OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2.split_power b j,
        OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2.split_power c r,
        hda, heb, hfc, hua, hvb, hwc]
    exact hnat
  have hab : a.Coprime b := by
    simpa only [← hua, ← hvb, Nat.coprime_pow_left_iff hi, Nat.coprime_pow_right_iff hj] using huv
  have ha : Nat.nthRoot (i / 2) u = a := by rw [← hua, Nat.nthRoot_pow hi.ne']
  have hb : Nat.nthRoot (j / 2) v = b := by rw [← hvb, Nat.nthRoot_pow hj.ne']
  have hc : Nat.nthRoot r (a ^ i + b ^ j) = c := by rw [eqn, Nat.nthRoot_pow (by omega : r ≠ 0)]
  have hex := exclude u v i j r
  dsimp only at hex
  rw [ha, hb, hc, hda, heb, hfc, hwc] at hex
  apply hex hu hv huv hsi hsj hsr hij hua hvb hcop hsize horder hpar hce hrf htwist hlocal _ _ eqn.symm
  · intro p k hp hpr
    exact ⟨fun hpa hki hjp => lift p k a b c i j r hp hpa hab hcop.1 hki hjp hpr eqn,
      fun hpb hkj hip => lift p k b a c j i r hp hpb hab.symm hcop.2 hkj hip hpr (by rwa [add_comm])⟩
  · have ha0 : 0 < a := by by_contra! hz; have h := Nat.eq_zero_of_le_zero hz; simp [h, hi.ne'] at hua; omega
    have hb0 : 0 < b := by by_contra! hz; have h := Nat.eq_zero_of_le_zero hz; simp [h, hj.ne'] at hvb; omega
    intro hC
    exact ⟨fun hA hB => chords a b c i j r ha0 hb0 hcop.1 hA hC hB eqn,
      fun hB hA => chords b a c j i r hb0 ha0 hcop.2 hB hC hA (by rwa [add_comm])⟩

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1

import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1_H2_R2
import Mathlib

/-! For primes congruent to five modulo eight, the two even Tunnell forms each have
four representations with zero third coordinate. All other representations occur
in groups of eight under coordinate sign changes. -/

private lemma sq_mod_eight_ne_five (a : ℤ) : a ^ 2 % 8 ≠ 5 := by
  rw [pow_two, Int.mul_emod]
  have hlo : 0 ≤ a % 8 := Int.emod_nonneg _ (by decide)
  have hhi : a % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  interval_cases a % 8 <;> decide

private lemma coordinates_ne_zero {p x y q : ℤ} (hmod : p % 8 = 5)
    (h : 4 * x ^ 2 + y ^ 2 + 8 * q = p) : x ≠ 0 ∧ y ≠ 0 := by
  have hxy : (4 * x ^ 2 + y ^ 2) % 8 = 5 := by omega
  constructor
  · intro hx
    subst x
    exact sq_mod_eight_ne_five y (by simpa using hxy)
  · intro hy
    subst y
    simp at hxy
    omega

private lemma positive_binary_exists {p : ℕ} (hp : p.Prime) (hmod : p % 8 = 5) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ 4 * x ^ 2 + y ^ 2 = (p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (show p % 4 ≠ 3 by omega)
  have hmod' : (p : ℤ) % 8 = 5 := by exact_mod_cast hmod
  have of_even (u v : ℕ) (h : u ^ 2 + v ^ 2 = p) (hu : Even u) :
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ 4 * x ^ 2 + y ^ 2 = (p : ℤ) := by
    obtain ⟨x, rfl⟩ := hu
    have h' : ((x : ℤ) + x) ^ 2 + (v : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h
    have heq : 4 * (x : ℤ) ^ 2 + (v : ℤ) ^ 2 = (p : ℤ) := by
      nlinarith only [h']
    have hn := coordinates_ne_zero hmod' (q := 0) (by simpa using heq)
    exact ⟨x, v, lt_of_le_of_ne (by positivity) hn.1.symm,
      lt_of_le_of_ne (by positivity) hn.2.symm, heq⟩
  rcases Nat.even_or_odd a with ha | ha
  · exact of_even a b hab ha
  · have ho : Odd (a ^ 2 + b ^ 2) := by
      rw [hab, Nat.odd_iff]
      omega
    have hb : Even b := Nat.not_odd_iff_even.mp fun hb =>
      Nat.not_odd_iff_even.mpr ((Nat.odd_add.mp ho).mp ha.pow) hb.pow
    exact of_even b a (by simpa only [add_comm] using hab) hb

private lemma positive_binary_unique {p : ℕ} (hp : p.Prime) {x y u v : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hxy : 4 * x ^ 2 + y ^ 2 = (p : ℤ)) (huv : 4 * u ^ 2 + v ^ 2 = (p : ℤ)) :
    x = u ∧ y = v := by
  have hfactor : (x * v - y * u) * (x * v + y * u) = (p : ℤ) * (x ^ 2 - u ^ 2) := by
    linear_combination x ^ 2 * huv - u ^ 2 * hxy
  have hbound : 2 * (x * v + y * u) ≤ (p : ℤ) := by
    nlinarith only [hxy, huv, sq_nonneg (2 * x - v), sq_nonneg (y - 2 * u)]
  have hp0 : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have hxv := mul_pos hx hv
  have hyu := mul_pos hy hu
  have hsmall : x * v + y * u < (p : ℤ) := by linarith
  have hprime := Nat.prime_iff_prime_int.mp hp
  have hzero : x * v - y * u = 0 := by
    rcases hprime.dvd_or_dvd ⟨_, hfactor⟩ with hd | hd
    · exact Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by linarith, by linarith⟩)
    · have he := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by linarith, hsmall⟩)
      linarith
  rw [hzero, zero_mul] at hfactor
  have hxsq : x ^ 2 = u ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfactor.symm).resolve_left hp0.ne')
  have hxu : x = u := (sq_eq_sq_iff_eq_or_eq_neg.mp hxsq).resolve_right (by omega)
  subst u
  have hysq : y ^ 2 = v ^ 2 := by linarith only [hxy, huv]
  exact ⟨rfl, (sq_eq_sq_iff_eq_or_eq_neg.mp hysq).resolve_right (by omega)⟩

private def representations (p : ℕ) (k : ℤ) : Set (ℤ × ℤ × ℤ) :=
  {t | 4 * t.1 ^ 2 + t.2.1 ^ 2 + 8 * (k * t.2.2 ^ 2) = (p : ℤ)}

-- The finite box bound is also used in @grigiq's small-case count
-- in `CongruentNumber.Tunnell_even_converse.R1.H1`.
private lemma representations_finite (p : ℕ) {k : ℤ} (hk : 0 < k) :
    (representations p k).Finite := by
  let I : Set ℤ := Set.Icc (-(p : ℤ)) p
  have hI : I.Finite := Set.finite_Icc _ _
  refine (hI.prod (hI.prod hI)).subset ?_
  rintro ⟨x, y, z⟩ h
  change 4 * x ^ 2 + y ^ 2 + 8 * (k * z ^ 2) = (p : ℤ) at h
  have mem_box (a : ℤ) (ha : a ^ 2 ≤ (p : ℤ)) : a ∈ I := by
    have hab := (Int.natAbs_le_self_sq a).trans ha
    rw [Int.natCast_natAbs] at hab
    exact abs_le.mp hab
  have hz : z ^ 2 ≤ 8 * (k * z ^ 2) := by
    simpa only [one_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ 8 * k by omega) (sq_nonneg z)
  have hz0 := (sq_nonneg z).trans hz
  exact ⟨mem_box x (by linarith only [h, sq_nonneg x, sq_nonneg y, hz0]),
    mem_box y (by linarith only [h, sq_nonneg x, hz0]),
    mem_box z (by linarith only [h, sq_nonneg x, sq_nonneg y, hz])⟩

/-- An involution that changes the sign of a nonzero coordinate pairs the positive
and negative parts of a finite set. -/
private lemma ncard_eq_two_mul_pos {α : Type*} (s : Set α) (hs : s.Finite)
    (coord : α → ℤ) (flip : α → α) (hflip : Function.Involutive flip)
    (hmem : ∀ t ∈ s, flip t ∈ s) (hcoord : ∀ t, coord (flip t) = -coord t)
    (hne : ∀ t ∈ s, coord t ≠ 0) :
    s.ncard = 2 * {t ∈ s | 0 < coord t}.ncard := by
  let pos : Set α := {t ∈ s | 0 < coord t}
  let neg : Set α := {t ∈ s | coord t < 0}
  change s.ncard = 2 * pos.ncard
  have hp : pos.Finite := hs.subset fun _ ht => ht.1
  have hn : neg.Finite := hs.subset fun _ ht => ht.1
  have hdis : Disjoint pos neg :=
    Set.disjoint_left.mpr fun _ ht hu => (not_lt_of_ge ht.2.le) hu.2
  have hunion : s = pos ∪ neg := by
    ext t
    change t ∈ s ↔ (t ∈ s ∧ 0 < coord t) ∨ (t ∈ s ∧ coord t < 0)
    constructor
    · intro ht
      rcases lt_or_gt_of_ne (hne _ ht) with hh | hh
      · exact Or.inr ⟨ht, hh⟩
      · exact Or.inl ⟨ht, hh⟩
    · exact fun h => h.elim And.left And.left
  have hcard : neg.ncard = pos.ncard := by
    apply Set.ncard_congr (fun t _ => flip t)
    · intro t ht
      exact ⟨hmem _ ht.1, by rw [hcoord]; exact neg_pos.mpr ht.2⟩
    · exact fun _ _ _ _ h => hflip.injective h
    · intro t ht
      exact ⟨flip t, ⟨hmem _ ht.1, by rw [hcoord]; exact neg_neg_of_pos ht.2⟩, hflip t⟩
  calc
    s.ncard = pos.ncard + neg.ncard := by rw [hunion, Set.ncard_union_eq hdis hp hn]
    _ = _ := by rw [hcard, two_mul]

private lemma representations_ncard {p : ℕ} (hp : p.Prime) (hmod : p % 8 = 5)
    {k : ℤ} (hk : 0 < k) : ∃ m : ℕ, (representations p k).ncard = 4 + 8 * m := by
  let s := representations p k
  let sx := {t ∈ s | 0 < t.1}
  let sxy := {t ∈ sx | 0 < t.2.1}
  let szero := {t ∈ sxy | t.2.2 = 0}
  let snz := {t ∈ sxy | t.2.2 ≠ 0}
  have hs : s.Finite := representations_finite p hk
  have hsx : sx.Finite := hs.subset fun _ ht => ht.1
  have hsxy : sxy.Finite := hsx.subset fun _ ht => ht.1
  have hszero : szero.Finite := hsxy.subset fun _ ht => ht.1
  have hsnz : snz.Finite := hsxy.subset fun _ ht => ht.1
  have hmod' : (p : ℤ) % 8 = 5 := by exact_mod_cast hmod
  have hnonzero (t : ℤ × ℤ × ℤ) (ht : t ∈ s) : t.1 ≠ 0 ∧ t.2.1 ≠ 0 :=
    coordinates_ne_zero hmod' ht
  have hx : s.ncard = 2 * sx.ncard := by
    refine ncard_eq_two_mul_pos s hs Prod.fst (fun t => (-t.1, t.2))
      (fun t => by simp) ?_ (fun _ => rfl) (fun t ht => (hnonzero t ht).1)
    intro t ht
    simpa [s, representations] using ht
  have hy : sx.ncard = 2 * sxy.ncard := by
    refine ncard_eq_two_mul_pos sx hsx (fun t => t.2.1) (fun t => (t.1, -t.2.1, t.2.2))
      (fun t => by simp) ?_ (fun _ => rfl) (fun t ht => (hnonzero t ht.1).2)
    intro t ht
    simpa [sx, s, representations] using ht
  have hz : snz.ncard = 2 * {t ∈ snz | 0 < t.2.2}.ncard := by
    refine ncard_eq_two_mul_pos snz hsnz (fun t => t.2.2) (fun t => (t.1, t.2.1, -t.2.2))
      (fun t => by simp) ?_ (fun _ => rfl) (fun _ ht => ht.2)
    intro t ht
    simpa [snz, sxy, sx, s, representations] using ht
  have hsplit : sxy = szero ∪ snz := by
    ext t
    by_cases h : t.2.2 = 0 <;> simp [szero, snz, h]
  have hdis : Disjoint szero snz := Set.disjoint_left.mpr fun _ ht hu => hu.2 ht.2
  have hsum : sxy.ncard = szero.ncard + snz.ncard := by
    rw [hsplit, Set.ncard_union_eq hdis hszero hsnz]
  have hone : szero.ncard = 1 := by
    obtain ⟨a, b, ha, hb, hab⟩ := positive_binary_exists hp hmod
    refine Set.ncard_eq_one.mpr ⟨(a, b, 0), ?_⟩
    ext ⟨x, y, z⟩
    constructor
    · intro ht
      obtain ⟨⟨⟨heq, hx⟩, hy⟩, hz⟩ := ht
      change z = 0 at hz
      subst z
      have hxy : 4 * x ^ 2 + y ^ 2 = (p : ℤ) := by
        simpa [s, representations] using heq
      obtain ⟨rfl, rfl⟩ := positive_binary_unique hp hx hy ha hb hxy hab
      exact Set.mem_singleton _
    · intro ht
      rw [Set.mem_singleton_iff.mp ht]
      exact ⟨⟨⟨by simpa [s, representations] using hab, ha⟩, hb⟩, rfl⟩
  refine ⟨{t ∈ snz | 0 < t.2.2}.ncard, ?_⟩
  change s.ncard = _
  rw [hx, hy, hsum, hone, hz]
  ring

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R2.H1 := by
  intro p hp hmod
  have hC : CongruentNumber.C (2 * p) = representations p 4 := by
    ext ⟨x, y, z⟩
    change (↑(2 * p) : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + 64 * z ^ 2 ↔
      4 * x ^ 2 + y ^ 2 + 8 * (4 * z ^ 2) = (p : ℤ)
    push_cast
    constructor <;> intro h <;> linarith only [h]
  have hD : CongruentNumber.D (2 * p) = representations p 1 := by
    ext ⟨x, y, z⟩
    change (↑(2 * p) : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + 16 * z ^ 2 ↔
      4 * x ^ 2 + y ^ 2 + 8 * (1 * z ^ 2) = (p : ℤ)
    push_cast
    constructor <;> intro h <;> linarith only [h]
  obtain ⟨c, hc⟩ := representations_ncard hp hmod (k := 4) (by decide)
  obtain ⟨d, hd⟩ := representations_ncard hp hmod (k := 1) (by decide)
  rw [hC, hD, hc, hd]
  push_cast
  omega

import OMAReductions.R_oeis_a263998_R1_H2_R1_H1_R1
import Mathlib

namespace OMA_a263998_H1

open Finset

abbrev Z2 := Zsqrtd (-2)

private lemma z2_norm_eq (z : Z2) : z.norm = z.re ^ 2 + 2 * z.im ^ 2 := by
  rw [Zsqrtd.norm_def]
  ring

private lemma z2_norm_nonneg (z : Z2) : 0 ≤ z.norm := by
  rw [z2_norm_eq]
  positivity

private lemma z2_norm_eq_zero_iff (z : Z2) : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro h
    rw [z2_norm_eq] at h
    have hre : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have him : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    exact Zsqrtd.ext hre him
  · rintro rfl
    simp

private lemma z2_norm_pos_iff (z : Z2) : 0 < z.norm ↔ z ≠ 0 := by
  constructor
  · intro h hz
    rw [hz, Zsqrtd.norm_zero] at h
    omega
  · intro hz
    have h0 := z2_norm_nonneg z
    have hne : z.norm ≠ 0 := fun h => hz ((z2_norm_eq_zero_iff z).mp h)
    omega

private lemma z2_norm_eq_one_iff (z : Z2) : z.norm = 1 ↔ z = 1 ∨ z = -1 := by
  rw [z2_norm_eq]
  constructor
  · intro h
    have him : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have hre2 : z.re ^ 2 = 1 := by nlinarith
    have hre : z.re = 1 ∨ z.re = -1 := sq_eq_one_iff.mp hre2
    rcases hre with h1 | hm1
    · left; exact Zsqrtd.ext h1 him
    · right; exact Zsqrtd.ext hm1 him
  · rintro (rfl | rfl) <;> norm_num

private lemma z2_isUnit_iff (z : Z2) : IsUnit z ↔ z.norm = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : (u : Z2).norm * (↑u⁻¹ : Z2).norm = 1 := by
      rw [← Zsqrtd.norm_mul, Units.mul_inv, Zsqrtd.norm_one]
    have ha : 0 ≤ (u : Z2).norm := z2_norm_nonneg _
    have hb : 0 ≤ (↑u⁻¹ : Z2).norm := z2_norm_nonneg _
    have hbpos : 0 < (↑u⁻¹ : Z2).norm := by nlinarith
    have hb1 : 1 ≤ (↑u⁻¹ : Z2).norm := by omega
    nlinarith
  · intro h
    rcases (z2_norm_eq_one_iff z).mp h with rfl | rfl
    · exact isUnit_one
    · exact isUnit_one.neg

private lemma z2_isUnit_eq_pm_one {z : Z2} (hu : IsUnit z) : z = 1 ∨ z = -1 :=
  (z2_norm_eq_one_iff z).mp ((z2_isUnit_iff z).mp hu)

private lemma z2_associated_iff (a b : Z2) : Associated a b ↔ a = b ∨ a = -b := by
  constructor
  · rintro ⟨u, rfl⟩
    rcases z2_isUnit_eq_pm_one u.isUnit with h | h
    · left; simp [h]
    · right; simp [h]
  · rintro (rfl | rfl)
    · exact Associated.refl _
    · exact ⟨-1, by simp⟩

-- Euclidean domain structure on Z2 via rational rounding of (x * star y) / y.norm
private def divZ2 (x y : Z2) : Z2 :=
  let w := x * star y
  let n : ℚ := y.norm
  ⟨round ((w.re : ℚ) / n), round ((w.im : ℚ) / n)⟩

private def modZ2 (x y : Z2) : Z2 :=
  x - y * divZ2 x y

private lemma divZ2_zero (x : Z2) : divZ2 x 0 = 0 := by
  simp [divZ2]
  rfl

private lemma norm_modZ2_lt (x : Z2) {y : Z2} (hy : y ≠ 0) :
    (modZ2 x y).norm < y.norm := by
  have hypos : 0 < y.norm := (z2_norm_pos_iff y).mpr hy
  have hyq : (0 : ℚ) < (y.norm : ℚ) := by exact_mod_cast hypos
  set q := divZ2 x y
  set r := modZ2 x y
  set w := x * star y
  have hrw : r * star y = w - (y.norm : Z2) * q := by
    dsimp [r, modZ2, w]
    rw [sub_mul, mul_assoc, mul_comm q (star y), ← mul_assoc, ← Zsqrtd.norm_eq_mul_conj]
  have hre_eq : ((r * star y).re : ℚ) = (w.re : ℚ) - (y.norm : ℚ) * (q.re : ℚ) := by
    rw [hrw]
    simp only [Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
      mul_zero, zero_mul, add_zero]
    push_cast
    ring
  have him_eq : ((r * star y).im : ℚ) = (w.im : ℚ) - (y.norm : ℚ) * (q.im : ℚ) := by
    rw [hrw]
    simp only [Zsqrtd.im_sub, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
      mul_zero, zero_mul, add_zero]
    push_cast
    ring
  have hre_le : |((r * star y).re : ℚ)| ≤ (y.norm : ℚ) / 2 := by
    have hrnd : |(w.re : ℚ) / (y.norm : ℚ) - (q.re : ℚ)| ≤ 1 / 2 := by
      simpa [q, divZ2, w] using abs_sub_round ((w.re : ℚ) / (y.norm : ℚ))
    have hmul := mul_le_mul_of_nonneg_left hrnd hyq.le
    have h1 : |(w.re : ℚ) - (y.norm : ℚ) * (q.re : ℚ)| =
        (y.norm : ℚ) * |(w.re : ℚ) / (y.norm : ℚ) - (q.re : ℚ)| := by
      calc |(w.re : ℚ) - (y.norm : ℚ) * (q.re : ℚ)|
          = |(y.norm : ℚ) * ((w.re : ℚ) / (y.norm : ℚ) - (q.re : ℚ))| := by
            congr 1; field_simp [hyq.ne']
        _ = |(y.norm : ℚ)| * |(w.re : ℚ) / (y.norm : ℚ) - (q.re : ℚ)| := abs_mul _ _
        _ = (y.norm : ℚ) * |(w.re : ℚ) / (y.norm : ℚ) - (q.re : ℚ)| := by rw [abs_of_pos hyq]
    rw [hre_eq, h1]
    linarith
  have him_le : |((r * star y).im : ℚ)| ≤ (y.norm : ℚ) / 2 := by
    have hrnd : |(w.im : ℚ) / (y.norm : ℚ) - (q.im : ℚ)| ≤ 1 / 2 := by
      simpa [q, divZ2, w] using abs_sub_round ((w.im : ℚ) / (y.norm : ℚ))
    have hmul := mul_le_mul_of_nonneg_left hrnd hyq.le
    have h1 : |(w.im : ℚ) - (y.norm : ℚ) * (q.im : ℚ)| =
        (y.norm : ℚ) * |(w.im : ℚ) / (y.norm : ℚ) - (q.im : ℚ)| := by
      calc |(w.im : ℚ) - (y.norm : ℚ) * (q.im : ℚ)|
          = |(y.norm : ℚ) * ((w.im : ℚ) / (y.norm : ℚ) - (q.im : ℚ))| := by
            congr 1; field_simp [hyq.ne']
        _ = |(y.norm : ℚ)| * |(w.im : ℚ) / (y.norm : ℚ) - (q.im : ℚ)| := abs_mul _ _
        _ = (y.norm : ℚ) * |(w.im : ℚ) / (y.norm : ℚ) - (q.im : ℚ)| := by rw [abs_of_pos hyq]
    rw [him_eq, h1]
    linarith
  have hre_sq : ((r * star y).re : ℚ) ^ 2 ≤ ((y.norm : ℚ) / 2) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg ((r * star y).re : ℚ)]) hre_le
  have him_sq : ((r * star y).im : ℚ) ^ 2 ≤ ((y.norm : ℚ) / 2) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg ((r * star y).im : ℚ)]) him_le
  have hnorm_q : ((r * star y).norm : ℚ) < (y.norm : ℚ) ^ 2 := by
    have heq : ((r * star y).norm : ℚ) =
        ((r * star y).re : ℚ) ^ 2 + 2 * ((r * star y).im : ℚ) ^ 2 := by
      exact_mod_cast z2_norm_eq (r * star y)
    rw [heq]
    nlinarith
  have hmul_norm : ((r * star y).norm : ℚ) = (r.norm : ℚ) * (y.norm : ℚ) := by
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj]
    push_cast
    rfl
  rw [hmul_norm] at hnorm_q
  have hrlt : (r.norm : ℚ) < (y.norm : ℚ) := by nlinarith
  exact_mod_cast hrlt

private lemma natAbs_norm_eq (z : Z2) : (z.norm.natAbs : ℤ) = z.norm :=
  Int.natAbs_of_nonneg (z2_norm_nonneg z)

private lemma natAbs_norm_mul (a b : Z2) :
    (a * b).norm.natAbs = a.norm.natAbs * b.norm.natAbs := by
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]

private lemma natAbs_norm_modZ2_lt (x : Z2) {y : Z2} (hy : y ≠ 0) :
    (modZ2 x y).norm.natAbs < y.norm.natAbs := by
  have h := norm_modZ2_lt x hy
  have h1 := natAbs_norm_eq (modZ2 x y)
  have h2 := natAbs_norm_eq y
  omega

private instance instEuclideanDomainZ2 : EuclideanDomain Z2 :=
  { (inferInstance : CommRing Z2),
    (inferInstance : Nontrivial Z2) with
    quotient := divZ2
    remainder := modZ2
    quotient_zero := divZ2_zero
    quotient_mul_add_remainder_eq := fun x y => by simp [modZ2]
    r := fun a b => a.norm.natAbs < b.norm.natAbs
    r_wellFounded := InvImage.wf (fun a : Z2 => a.norm.natAbs) wellFounded_lt
    remainder_lt := fun x y hy => natAbs_norm_modZ2_lt x hy
    mul_left_not_lt := fun a b hb => by
      change ¬ (a * b).norm.natAbs < a.norm.natAbs
      rw [natAbs_norm_mul]
      have hbpos : 1 ≤ b.norm.natAbs := by
        have h := (z2_norm_pos_iff b).mpr hb
        have heq := natAbs_norm_eq b
        omega
      exact not_lt_of_ge (Nat.le_mul_of_pos_right _ hbpos) }

private lemma z2_irreducible_iff_prime {p : Z2} : Irreducible p ↔ Prime p :=
  UniqueFactorizationMonoid.irreducible_iff_prime

private lemma z2_associated_of_mul_left {c x y : Z2} (hc : c ≠ 0)
    (h : Associated (c * x) (c * y)) : Associated x y := by
  rw [z2_associated_iff] at h ⊢
  rcases h with h1 | h2
  · exact Or.inl (mul_left_cancel₀ hc h1)
  · exact Or.inr (mul_left_cancel₀ hc (by linear_combination h2))

private lemma z2_exists_irreducible_dvd :
    ∀ n : ℕ, ∀ z : Z2, z.norm.natAbs = n → 1 < n → ∃ π : Z2, Irreducible π ∧ π ∣ z := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hzn hn
    by_cases hirr : Irreducible z
    · exact ⟨z, hirr, dvd_refl z⟩
    · have hz0 : z ≠ 0 := by
        intro h
        rw [h, Zsqrtd.norm_zero] at hzn
        omega
      have hnu : ¬ IsUnit z := by
        rw [z2_isUnit_iff]
        have := natAbs_norm_eq z
        omega
      rw [irreducible_iff] at hirr
      push_neg at hirr
      obtain ⟨a, b, hab, hau, hbu⟩ := hirr hnu
      have ha1 : 1 < a.norm.natAbs := by
        have ha0 : a ≠ 0 := fun h => hz0 (by rw [hab, h, zero_mul])
        have hpos := (z2_norm_pos_iff a).mpr ha0
        have heq := natAbs_norm_eq a
        have hne1 : a.norm ≠ 1 := fun h => hau ((z2_isUnit_iff a).mpr h)
        omega
      have hb1 : 1 < b.norm.natAbs := by
        have hb0 : b ≠ 0 := fun h => hz0 (by rw [hab, h, mul_zero])
        have hpos := (z2_norm_pos_iff b).mpr hb0
        have heq := natAbs_norm_eq b
        have hne1 : b.norm ≠ 1 := fun h => hbu ((z2_isUnit_iff b).mpr h)
        omega
      have hmul : a.norm.natAbs * b.norm.natAbs = n := by
        rw [← natAbs_norm_mul, ← hab, hzn]
      have halt : a.norm.natAbs < n := by nlinarith
      obtain ⟨π, hπirr, hπa⟩ := ih a.norm.natAbs halt a rfl ha1
      exact ⟨π, hπirr, dvd_trans hπa ⟨b, hab⟩⟩

private lemma z2_prime_dvd_nat_prime {π : Z2} (hπ : Prime π) :
    ∀ n : ℕ, 0 < n → π ∣ (n : Z2) → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ π ∣ (p : Z2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hdvd
    by_cases hn1 : n = 1
    · subst hn1
      simp only [Nat.cast_one] at hdvd
      exact absurd (isUnit_of_dvd_one hdvd) hπ.not_unit
    · by_cases hnp : n.Prime
      · exact ⟨n, hnp, dvd_refl n, hdvd⟩
      · have hgt : 1 < n := by omega
        set p := n.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hpn : p ∣ n := Nat.minFac_dvd n
        obtain ⟨m, hm⟩ := hpn
        have hcast : (n : Z2) = (p : Z2) * (m : Z2) := by
          rw [hm, Nat.cast_mul]
        rw [hcast] at hdvd
        rcases hπ.dvd_or_dvd hdvd with h1 | h2
        · exact ⟨p, hp, ⟨m, hm⟩, h1⟩
        · have hmpos : 0 < m := by
            rcases Nat.eq_zero_or_pos m with rfl | h
            · simp at hm; omega
            · exact h
          have hmlt : m < n := by
            have hp2 : 2 ≤ p := hp.two_le
            nlinarith
          obtain ⟨q, hq, hqm, hqπ⟩ := ih m hmlt hmpos h2
          exact ⟨q, hq, dvd_trans hqm ⟨p, by linarith⟩, hqπ⟩

private lemma z2_irreducible_norm_prime_or_sq {π : Z2} (hπ : Irreducible π) :
    ∃ p : ℕ, p.Prime ∧ π ∣ (p : Z2) ∧ (π.norm.natAbs = p ∨ π.norm.natAbs = p ^ 2) := by
  have hπp : Prime π := z2_irreducible_iff_prime.mp hπ
  have hpos : 0 < π.norm.natAbs := by
    have := (z2_norm_pos_iff π).mpr hπp.ne_zero
    have := natAbs_norm_eq π
    omega
  have hdvd_norm : π ∣ (π.norm.natAbs : Z2) := by
    have heq : ((π.norm.natAbs : ℕ) : Z2) = (π.norm : Z2) := by
      rw [← Int.cast_natCast, natAbs_norm_eq π]
    rw [heq, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right π (star π)
  obtain ⟨p, hp, _, hπp_dvd⟩ := z2_prime_dvd_nat_prime hπp π.norm.natAbs hpos hdvd_norm
  obtain ⟨w, hw⟩ := hπp_dvd
  have hnm : π.norm.natAbs * w.norm.natAbs = p ^ 2 := by
    rw [← natAbs_norm_mul, ← hw, Zsqrtd.norm_natCast]
    have : ((p : ℤ) * (p : ℤ)).natAbs = p ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, sq]
    exact this
  have hπgt : 1 < π.norm.natAbs := by
    have hne1 : π.norm ≠ 1 := fun h => hπ.not_isUnit ((z2_isUnit_iff π).mpr h)
    have := natAbs_norm_eq π
    omega
  have hdiv : π.norm.natAbs ∣ p ^ 2 := ⟨w.norm.natAbs, hnm.symm⟩
  rw [Nat.dvd_prime_pow hp] at hdiv
  obtain ⟨j, hjle, hj⟩ := hdiv
  have hjne0 : j ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hj
    omega
  have hj12 : j = 1 ∨ j = 2 := by omega
  rcases hj12 with rfl | rfl
  · exact ⟨p, hp, ⟨w, hw⟩, Or.inl (by simpa using hj)⟩
  · exact ⟨p, hp, ⟨w, hw⟩, Or.inr hj⟩

-- Canonical representative among ±z
private def PosZ2 (z : Z2) : Prop :=
  0 < z.re ∨ (z.re = 0 ∧ 0 < z.im)

private instance : DecidablePred PosZ2 := fun z => by
  unfold PosZ2
  infer_instance

private def canonZ2 (z : Z2) : Z2 :=
  if PosZ2 z then z else -z

private lemma posZ2_or_neg {z : Z2} (hz : z ≠ 0) : PosZ2 z ∨ PosZ2 (-z) := by
  by_cases hre : 0 < z.re
  · exact Or.inl (Or.inl hre)
  · by_cases hre0 : z.re = 0
    · have him : z.im ≠ 0 := fun h => hz (Zsqrtd.ext hre0 h)
      rcases lt_or_gt_of_ne him with hlt | hgt
      · exact Or.inr (Or.inr ⟨by simp [hre0], by simp; omega⟩)
      · exact Or.inl (Or.inr ⟨hre0, hgt⟩)
    · exact Or.inr (Or.inl (by simp; omega))

private lemma not_posZ2_neg {z : Z2} (h : PosZ2 z) : ¬ PosZ2 (-z) := by
  rcases h with h1 | ⟨h1, h2⟩ <;> simp [PosZ2, h1] <;> omega

private lemma posZ2_canonZ2 {z : Z2} (hz : z ≠ 0) : PosZ2 (canonZ2 z) := by
  unfold canonZ2
  split_ifs with h
  · exact h
  · rcases posZ2_or_neg hz with h1 | h2
    · exact absurd h1 h
    · exact h2

private lemma canonZ2_norm (z : Z2) : (canonZ2 z).norm = z.norm := by
  unfold canonZ2
  split_ifs <;> simp

private lemma canonZ2_associated (z : Z2) : Associated (canonZ2 z) z := by
  unfold canonZ2
  split_ifs
  · exact Associated.refl _
  · exact (z2_associated_iff _ _).mpr (Or.inr (by simp))

private lemma eq_of_associated_of_posZ2 {a b : Z2} (hab : Associated a b)
    (ha : PosZ2 a) (hb : PosZ2 b) : a = b := by
  rcases (z2_associated_iff a b).mp hab with rfl | rfl
  · rfl
  · exact absurd ha (not_posZ2_neg hb)

private lemma canonZ2_eq_iff {a b : Z2} (ha : a ≠ 0) (hb : b ≠ 0) :
    canonZ2 a = canonZ2 b ↔ Associated a b := by
  constructor
  · intro h
    exact (canonZ2_associated a).symm.trans (h ▸ canonZ2_associated b)
  · intro hab
    exact eq_of_associated_of_posZ2
      ((canonZ2_associated a).trans (hab.trans (canonZ2_associated b).symm))
      (posZ2_canonZ2 ha) (posZ2_canonZ2 hb)

private lemma canonZ2_of_posZ2 {z : Z2} (hz : PosZ2 z) : canonZ2 z = z := by
  simp [canonZ2, hz]

-- Finsets of all solutions and canonical (positive) solutions of x^2 + 2*y^2 = r
private noncomputable def boxZ2 (r : ℕ) : Finset Z2 :=
  (Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ)).map
    ⟨fun xy => ⟨xy.1, xy.2⟩, fun ⟨a, b⟩ ⟨c, d⟩ h => by cases h; rfl⟩

private noncomputable def solZ2 (r : ℕ) : Finset Z2 :=
  (boxZ2 r).filter (fun z => z.norm = (r : ℤ))

private noncomputable def posSolZ2 (r : ℕ) : Finset Z2 :=
  (solZ2 r).filter PosZ2

private lemma mem_solZ2_iff {r : ℕ} {z : Z2} : z ∈ solZ2 r ↔ z.norm = (r : ℤ) := by
  simp only [solZ2, boxZ2, Finset.mem_filter, Finset.mem_map, Finset.mem_product,
    Finset.mem_Icc, Function.Embedding.coeFn_mk]
  constructor
  · exact fun h => h.2
  · intro hn
    refine ⟨⟨(z.re, z.im), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩, hn⟩
    all_goals
      rw [z2_norm_eq] at hn
      nlinarith [sq_nonneg z.re, sq_nonneg z.im]

private lemma mem_posSolZ2_iff {r : ℕ} {z : Z2} :
    z ∈ posSolZ2 r ↔ z.norm = (r : ℤ) ∧ PosZ2 z := by
  simp only [posSolZ2, Finset.mem_filter, mem_solZ2_iff]

private lemma card_filter_eq_card_solZ2 (r : ℕ) :
    ((Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ)).filter
      (fun xy ↦ xy.1 ^ 2 + 2 * xy.2 ^ 2 = (r : ℤ))).card = (solZ2 r).card := by
  refine Finset.card_bij (fun xy _ => (⟨xy.1, xy.2⟩ : Z2)) ?_ ?_ ?_
  · intro xy hxy
    simp only [Finset.mem_filter] at hxy
    rw [mem_solZ2_iff, z2_norm_eq]
    exact hxy.2
  · intro a _ b _ h
    exact Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)
  · intro z hz
    rw [mem_solZ2_iff, z2_norm_eq] at hz
    refine ⟨(z.re, z.im), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hz⟩ <;> nlinarith [sq_nonneg z.re, sq_nonneg z.im]

private lemma card_solZ2_eq_two_mul_posSolZ2 {r : ℕ} (hr : 0 < r) :
    (solZ2 r).card = 2 * (posSolZ2 r).card := by
  have hpart : solZ2 r = posSolZ2 r ∪ (solZ2 r).filter (fun z => ¬ PosZ2 z) := by
    ext z
    simp only [posSolZ2, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint (posSolZ2 r) ((solZ2 r).filter (fun z => ¬ PosZ2 z)) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp [posSolZ2] at h1 h2
    exact h2.2 h1.2
  have hcard_neg : ((solZ2 r).filter (fun z => ¬ PosZ2 z)).card = (posSolZ2 r).card := by
    refine Finset.card_bij (fun z _ => -z) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, mem_solZ2_iff] at hz
      rw [mem_posSolZ2_iff, Zsqrtd.norm_neg]
      refine ⟨hz.1, ?_⟩
      have hzne : z ≠ 0 := by
        intro h0
        rw [h0, Zsqrtd.norm_zero] at hz
        omega
      rcases posZ2_or_neg hzne with h1 | h2
      · exact absurd h1 hz.2
      · exact h2
    · intro a _ b _ h
      exact neg_inj.mp h
    · intro z hz
      rw [mem_posSolZ2_iff] at hz
      refine ⟨-z, ?_, neg_neg z⟩
      simp only [Finset.mem_filter, mem_solZ2_iff, Zsqrtd.norm_neg]
      exact ⟨hz.1, not_posZ2_neg hz.2⟩
  rw [hpart, Finset.card_union_of_disjoint hdisj, hcard_neg, two_mul]

-- Factoring an element of norm a * b when Coprime a b
private lemma z2_factor_coprime :
    ∀ n : ℕ, ∀ a b : ℕ, a * b = n → 0 < a → 0 < b → Nat.Coprime a b →
      ∀ z : Z2, z.norm = (a * b : ℕ) →
        ∃ x y : Z2, x.norm = (a : ℤ) ∧ y.norm = (b : ℤ) ∧ z = x * y := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hab ha hb hcop z hzn
    by_cases ha1 : a = 1
    · subst ha1
      refine ⟨1, z, by simp, ?_, by simp⟩
      simpa using hzn
    · by_cases hb1 : b = 1
      · subst hb1
        refine ⟨z, 1, ?_, by simp, by simp⟩
        simpa using hzn
      · have ha2 : 2 ≤ a := by omega
        have hb2 : 2 ≤ b := by omega
        have hgt : 1 < n := by nlinarith
        have hzn_abs : z.norm.natAbs = n := by
          have := natAbs_norm_eq z
          omega
        obtain ⟨π, hπirr, ⟨z', hz'⟩⟩ := z2_exists_irreducible_dvd n z hzn_abs hgt
        obtain ⟨p, hp, _, hπnorm⟩ := z2_irreducible_norm_prime_or_sq hπirr
        have hπ_dvd_n : π.norm.natAbs ∣ a * b := by
          refine ⟨z'.norm.natAbs, ?_⟩
          rw [← natAbs_norm_mul, ← hz', hzn_abs, hab]
        have hp_dvd_ab : p ∣ a * b := by
          rcases hπnorm with h1 | h2
          · rwa [← h1]
          · exact dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) (h2 ▸ hπ_dvd_n)
        rcases hp.dvd_mul.mp hp_dvd_ab with hpa | hpb
        · have hcop_πb : Nat.Coprime π.norm.natAbs b := by
            have hcpb : Nat.Coprime p b := hcop.coprime_dvd_left hpa
            rcases hπnorm with h1 | h2
            · rwa [h1]
            · rw [h2]; exact hcpb.pow_left 2
          have hπa : π.norm.natAbs ∣ a := hcop_πb.dvd_of_dvd_mul_right hπ_dvd_n
          obtain ⟨a', ha'⟩ := hπa
          have ha'pos : 0 < a' := by
            rcases Nat.eq_zero_or_pos a' with rfl | h
            · simp at ha'; omega
            · exact h
          have hπgt : 1 < π.norm.natAbs := by
            rcases hπnorm with h1 | h2
            · rw [h1]; exact hp.one_lt
            · rw [h2]; have := hp.two_le; nlinarith
          have hcop' : Nat.Coprime a' b := hcop.coprime_dvd_left ⟨π.norm.natAbs, by linarith⟩
          have hz'n : z'.norm = (a' * b : ℕ) := by
            have h1 : π.norm.natAbs * z'.norm.natAbs = π.norm.natAbs * (a' * b) := by
              rw [← natAbs_norm_mul, ← hz', hzn_abs, ← hab, ha', mul_assoc]
            have h2 : z'.norm.natAbs = a' * b := Nat.eq_of_mul_eq_mul_left (by omega) h1
            rw [← natAbs_norm_eq z', h2]
          have hlt : a' * b < n := by
            rw [← hab, ha', mul_assoc]
            have hpos : 0 < a' * b := Nat.mul_pos ha'pos hb
            nlinarith
          obtain ⟨x', y', hx', hy', hxy'⟩ := ih (a' * b) hlt a' b rfl ha'pos hb hcop' z' hz'n
          refine ⟨π * x', y', ?_, hy', ?_⟩
          · rw [Zsqrtd.norm_mul, hx', ← natAbs_norm_eq π]
            exact_mod_cast ha'.symm
          · rw [hz', hxy', mul_assoc]
        · have hcop_πa : Nat.Coprime π.norm.natAbs a := by
            have hcpa : Nat.Coprime p a := hcop.symm.coprime_dvd_left hpb
            rcases hπnorm with h1 | h2
            · rwa [h1]
            · rw [h2]; exact hcpa.pow_left 2
          have hπb : π.norm.natAbs ∣ b := hcop_πa.dvd_of_dvd_mul_left hπ_dvd_n
          obtain ⟨b', hb'⟩ := hπb
          have hb'pos : 0 < b' := by
            rcases Nat.eq_zero_or_pos b' with rfl | h
            · simp at hb'; omega
            · exact h
          have hπgt : 1 < π.norm.natAbs := by
            rcases hπnorm with h1 | h2
            · rw [h1]; exact hp.one_lt
            · rw [h2]; have := hp.two_le; nlinarith
          have hcop' : Nat.Coprime a b' := hcop.coprime_dvd_right ⟨π.norm.natAbs, by linarith⟩
          have hz'n : z'.norm = (a * b' : ℕ) := by
            have h1 : π.norm.natAbs * z'.norm.natAbs = π.norm.natAbs * (a * b') := by
              rw [← natAbs_norm_mul, ← hz', hzn_abs, ← hab, hb']
              ring
            have h2 : z'.norm.natAbs = a * b' := Nat.eq_of_mul_eq_mul_left (by omega) h1
            rw [← natAbs_norm_eq z', h2]
          have hlt : a * b' < n := by
            rw [← hab, hb']
            have hpos : 0 < a * b' := Nat.mul_pos ha hb'pos
            nlinarith
          obtain ⟨x', y', hx', hy', hxy'⟩ := ih (a * b') hlt a b' rfl ha hb'pos hcop' z' hz'n
          refine ⟨x', π * y', hx', ?_, ?_⟩
          · rw [Zsqrtd.norm_mul, hy', ← natAbs_norm_eq π]
            exact_mod_cast hb'.symm
          · rw [hz', hxy']; ring

-- Multiplicativity of (posSolZ2 r).card
private lemma card_posSolZ2_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    (posSolZ2 (a * b)).card = (posSolZ2 a).card * (posSolZ2 b).card := by
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => canonZ2 (p.1 * p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, mem_posSolZ2_iff] at hp
    rw [mem_posSolZ2_iff, canonZ2_norm, Zsqrtd.norm_mul, hp.1.1, hp.2.1]
    refine ⟨by push_cast; rfl, posZ2_canonZ2 ?_⟩
    intro h0
    have hnorm := congrArg Zsqrtd.norm h0
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero, hp.1.1, hp.2.1] at hnorm
    have hab : (0 : ℤ) < (a : ℤ) * (b : ℤ) := by positivity
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_product, mem_posSolZ2_iff] at hp₁ hp₂
    have h1ne : p₁.1 * p₁.2 ≠ 0 := by
      intro h0
      have := congrArg Zsqrtd.norm h0
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero, hp₁.1.1, hp₁.2.1] at this
      have : (0 : ℤ) < (a : ℤ) * (b : ℤ) := by positivity
      omega
    have h2ne : p₂.1 * p₂.2 ≠ 0 := by
      intro h0
      have := congrArg Zsqrtd.norm h0
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero, hp₂.1.1, hp₂.2.1] at this
      have : (0 : ℤ) < (a : ℤ) * (b : ℤ) := by positivity
      omega
    have hass : Associated (p₁.1 * p₁.2) (p₂.1 * p₂.2) :=
      (canonZ2_eq_iff h1ne h2ne).mp heq
    have hrel : IsRelPrime p₁.1 p₂.2 := by
      intro d hd1 hd2
      obtain ⟨u1, hu1⟩ := hd1
      obtain ⟨u2, hu2⟩ := hd2
      have hda : d.norm.natAbs ∣ a := by
        refine ⟨u1.norm.natAbs, ?_⟩
        rw [← natAbs_norm_mul, ← hu1, hp₁.1.1, Int.natAbs_natCast]
      have hdb : d.norm.natAbs ∣ b := by
        refine ⟨u2.norm.natAbs, ?_⟩
        rw [← natAbs_norm_mul, ← hu2, hp₂.2.1, Int.natAbs_natCast]
      have hd1' : d.norm.natAbs = 1 :=
        Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hda hdb)
      rw [z2_isUnit_iff, ← natAbs_norm_eq d, hd1']
      rfl
    have hdvd12 : p₁.1 ∣ p₂.1 * p₂.2 := dvd_trans (dvd_mul_right p₁.1 p₁.2) hass.dvd
    have hdvd1 : p₁.1 ∣ p₂.1 := hrel.dvd_of_dvd_mul_right hdvd12
    obtain ⟨w, hw⟩ := hdvd1
    have hwnorm : w.norm = 1 := by
      have hn := congrArg Zsqrtd.norm hw
      rw [Zsqrtd.norm_mul, hp₁.1.1, hp₂.1.1] at hn
      have ha' : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
      nlinarith
    have hass1 : Associated p₁.1 p₂.1 :=
      ⟨((z2_isUnit_iff w).mpr hwnorm).unit, by simpa using hw.symm⟩
    have hx : p₁.1 = p₂.1 := eq_of_associated_of_posZ2 hass1 hp₁.1.2 hp₂.1.2
    have hp1ne : p₁.1 ≠ 0 := by
      intro h0
      rw [h0, Zsqrtd.norm_zero] at hp₁
      omega
    have hass2 : Associated p₁.2 p₂.2 := by
      rw [← hx] at hass
      exact z2_associated_of_mul_left hp1ne hass
    have hy : p₁.2 = p₂.2 := eq_of_associated_of_posZ2 hass2 hp₁.2.2 hp₂.2.2
    exact Prod.ext hx hy
  · intro z hz
    rw [mem_posSolZ2_iff] at hz
    obtain ⟨x, y, hxn, hyn, hxy⟩ := z2_factor_coprime (a * b) a b rfl ha hb hcop z hz.1
    have hxne : x ≠ 0 := fun h0 => by rw [h0, Zsqrtd.norm_zero] at hxn; omega
    have hyne : y ≠ 0 := fun h0 => by rw [h0, Zsqrtd.norm_zero] at hyn; omega
    have hzne : z ≠ 0 := fun h0 => by rw [h0, Zsqrtd.norm_zero] at hz; have : 0 < a * b := Nat.mul_pos ha hb; omega
    have hcxne : canonZ2 x ≠ 0 := fun h0 => by
      have := canonZ2_norm x
      rw [h0, Zsqrtd.norm_zero] at this
      omega
    have hcyne : canonZ2 y ≠ 0 := fun h0 => by
      have := canonZ2_norm y
      rw [h0, Zsqrtd.norm_zero] at this
      omega
    refine ⟨(canonZ2 x, canonZ2 y), ?_, ?_⟩
    · simp only [Finset.mem_product, mem_posSolZ2_iff, canonZ2_norm]
      exact ⟨⟨hxn, posZ2_canonZ2 hxne⟩, ⟨hyn, posZ2_canonZ2 hyne⟩⟩
    · have hass : Associated (canonZ2 x * canonZ2 y) z := by
        rw [hxy]
        exact (canonZ2_associated x).mul_mul (canonZ2_associated y)
      rw [← canonZ2_of_posZ2 hz.2]
      exact (canonZ2_eq_iff (mul_ne_zero hcxne hcyne) hzne).mpr hass

-- Multiplicativity of sum_{d | r} chi8'(d)
private def chiSum (r : ℕ) : ℤ :=
  ∑ d ∈ r.divisors, ZMod.χ₈' d

private lemma chiSum_one : chiSum 1 = 1 := by
  simp [chiSum]

private lemma chiSum_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    chiSum (a * b) = chiSum a * chiSum b := by
  unfold chiSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp
    rw [Nat.mem_divisors]
    exact ⟨Nat.mul_dvd_mul hp.1.1 hp.2.1, (Nat.mul_pos ha hb).ne'⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_product, Nat.mem_divisors] at hp₁ hp₂
    have hc1 : Nat.Coprime p₁.1 p₂.2 := (hcop.coprime_dvd_left hp₁.1.1).coprime_dvd_right hp₂.2.1
    have hc2 : Nat.Coprime p₂.1 p₁.2 := (hcop.coprime_dvd_left hp₂.1.1).coprime_dvd_right hp₁.2.1
    have hd1 : p₁.1 ∣ p₂.1 := hc1.dvd_of_dvd_mul_right ⟨p₁.2, by linarith⟩
    have hd2 : p₂.1 ∣ p₁.1 := hc2.dvd_of_dvd_mul_right ⟨p₂.2, by linarith⟩
    have h1 : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
    have hp1pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos hp₁.1.1 ha
    have h2 : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hp1pos (by rw [← h1] at heq; exact heq)
    exact Prod.ext h1 h2
  · intro d hd
    rw [Nat.mem_divisors] at hd
    refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, ?_⟩
    · simp only [Finset.mem_product, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right d a, ha.ne'⟩, ⟨Nat.gcd_dvd_right d b, hb.ne'⟩⟩
    · have hgc : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
        (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
      have hdvd1 : Nat.gcd d a * Nat.gcd d b ∣ d :=
        hgc.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
      have hga_pos : 0 < Nat.gcd d a := Nat.gcd_pos_of_pos_right d ha
      have hcop_div : Nat.Coprime (d / Nat.gcd d a) (a / Nat.gcd d a) :=
        Nat.coprime_div_gcd_div_gcd hga_pos
      have hdvd_ab : d / Nat.gcd d a ∣ (a / Nat.gcd d a) * b := by
        obtain ⟨k, hk⟩ := hd.1
        refine ⟨k, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hga_pos
        calc Nat.gcd d a * (a / Nat.gcd d a * b)
            = (Nat.gcd d a * (a / Nat.gcd d a)) * b := by ring
          _ = a * b := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)]
          _ = d * k := hk
          _ = (Nat.gcd d a * (d / Nat.gcd d a)) * k := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)]
          _ = Nat.gcd d a * (d / Nat.gcd d a * k) := by ring
      have hdvd_b : d / Nat.gcd d a ∣ b := hcop_div.dvd_of_dvd_mul_left hdvd_ab
      have hdvd_d : d / Nat.gcd d a ∣ d := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d a)
      have hdvd_gb : d / Nat.gcd d a ∣ Nat.gcd d b := Nat.dvd_gcd hdvd_d hdvd_b
      have hdvd2 : d ∣ Nat.gcd d a * Nat.gcd d b := by
        conv_lhs => rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)]
        exact Nat.mul_dvd_mul_left (Nat.gcd d a) hdvd_gb
      exact Nat.dvd_antisymm hdvd1 hdvd2
  · intro p _
    simp only [Nat.cast_mul, map_mul]

private lemma card_posSolZ2_one : (posSolZ2 1).card = 1 := by
  have h : posSolZ2 1 = {1} := by
    ext z
    rw [mem_posSolZ2_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, hp⟩
      rcases (z2_norm_eq_one_iff z).mp (by simpa using hn) with rfl | rfl
      · rfl
      · simp [PosZ2] at hp
    · rintro rfl
      simp [PosZ2]
  rw [h, Finset.card_singleton]

-- Prime power case 1: p = 2
private def omega2 : Z2 := ⟨0, 1⟩

private lemma omega2_norm : omega2.norm = 2 := by
  simp [omega2, z2_norm_eq]

private lemma z2_norm_two_pow : ∀ k : ℕ, ∀ z : Z2, z.norm = (2 ^ k : ℕ) →
    Associated z (omega2 ^ k) := by
  intro k
  induction k with
  | zero =>
    intro z hz
    simp only [pow_zero, Nat.cast_one] at hz ⊢
    rcases (z2_norm_eq_one_iff z).mp hz with rfl | rfl
    · exact Associated.refl 1
    · exact (z2_associated_iff _ _).mpr (Or.inr (by simp))
  | succ k ih =>
    intro z hz
    rw [z2_norm_eq] at hz
    have hpow : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by
      push_cast; ring
    have heven : 2 ∣ z.re := by
      have h2 : 2 ∣ z.re ^ 2 := by omega
      exact Int.prime_two.dvd_of_dvd_pow h2
    obtain ⟨u, hu⟩ := heven
    let z' : Z2 := ⟨z.im, -u⟩
    have hmul : z = omega2 * z' := by
      ext <;> simp [omega2, z', hu] <;> ring
    have hz'norm : z'.norm = (2 ^ k : ℕ) := by
      rw [z2_norm_eq]
      dsimp [z']
      rw [hu, hpow] at hz
      push_cast at hz ⊢
      nlinarith
    have hass := ih z' hz'norm
    rw [hmul, pow_succ']
    exact (Associated.refl omega2).mul_mul hass

private lemma card_posSolZ2_two_pow (k : ℕ) : ((posSolZ2 (2 ^ k)).card : ℤ) = chiSum (2 ^ k) := by
  have hset : posSolZ2 (2 ^ k) = {canonZ2 (omega2 ^ k)} := by
    ext z
    rw [mem_posSolZ2_iff, Finset.mem_singleton]
    have hne : omega2 ^ k ≠ 0 := by
      intro h0
      have h1 : Zsqrtd.normMonoidHom (omega2 ^ k) = 0 := by
        change (omega2 ^ k).norm = 0
        rw [h0, Zsqrtd.norm_zero]
      rw [map_pow] at h1
      change omega2.norm ^ k = 0 at h1
      rw [omega2_norm] at h1
      exact absurd h1 (by positivity)
    constructor
    · rintro ⟨hn, hp⟩
      have hass := z2_norm_two_pow k z hn
      have hzne : z ≠ 0 := fun h0 => by
        rw [h0, Zsqrtd.norm_zero] at hn
        exact absurd hn.symm (by positivity)
      rw [← canonZ2_of_posZ2 hp]
      exact (canonZ2_eq_iff hzne hne).mpr hass
    · rintro rfl
      refine ⟨?_, posZ2_canonZ2 hne⟩
      rw [canonZ2_norm]
      change Zsqrtd.normMonoidHom (omega2 ^ k) = _
      rw [map_pow]
      change omega2.norm ^ k = _
      rw [omega2_norm]
      push_cast
      rfl
  rw [hset, Finset.card_singleton, Nat.cast_one]
  unfold chiSum
  rw [Nat.sum_divisors_prime_pow Nat.prime_two, Finset.sum_range_succ']
  simp only [pow_zero, Nat.cast_one, map_one]
  have hzero : ∀ j ∈ Finset.range k, ZMod.χ₈' ((2 ^ (j + 1) : ℕ) : ZMod 8) = 0 := by
    intro j _
    rw [ZMod.χ₈'_nat_eq_if_mod_eight]
    have hev : (2 ^ (j + 1)) % 2 = 0 := by
      rw [pow_succ']
      omega
    simp [hev]
  rw [Finset.sum_eq_zero hzero, zero_add]

-- Prime power case 2: odd prime p with p % 8 = 5 or p % 8 = 7 (inert)
private lemma z2_inert_not_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : ¬ (p % 8 = 1 ∨ p % 8 = 3)) :
    ∀ x y : ℤ, (x ^ 2 + 2 * y ^ 2 : ℤ) % p = 0 → (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hnsq : ¬ IsSquare (-2 : ZMod p) := by
    rwa [ZMod.exists_sq_eq_neg_two_iff hp2]
  intro x y hxy
  have hmodz : ((x : ZMod p) ^ 2 + 2 * (y : ZMod p) ^ 2) = 0 := by
    have hdvd : (p : ℤ) ∣ x ^ 2 + 2 * y ^ 2 := Int.dvd_of_emod_eq_zero hxy
    have h0 : ((x ^ 2 + 2 * y ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    push_cast at h0
    exact h0
  have hy0 : (y : ZMod p) = 0 := by
    by_contra hyne
    apply hnsq
    refine ⟨(x : ZMod p) / (y : ZMod p), ?_⟩
    have h1 : (x : ZMod p) ^ 2 = -2 * (y : ZMod p) ^ 2 := by
      linear_combination hmodz
    field_simp [hyne]
    linear_combination -h1
  have hpy : (p : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy0
  have hx0 : (x : ZMod p) = 0 := by
    rw [hy0] at hmodz
    have : (x : ZMod p) * (x : ZMod p) = 0 := by linear_combination hmodz
    exact mul_self_eq_zero.mp this
  have hpx : (p : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx0
  exact ⟨hpx, hpy⟩

private lemma card_posSolZ2_inert_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : ¬ (p % 8 = 1 ∨ p % 8 = 3)) :
    ∀ k : ℕ, ((posSolZ2 (p ^ k)).card : ℤ) = chiSum (p ^ k) := by
  have hchi : ZMod.χ₈' (p : ZMod 8) = -1 := by
    rw [ZMod.χ₈'_nat_eq_if_mod_eight]
    have hodd : p % 2 ≠ 0 := by
      intro h0
      have hd2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.eq_one_or_self_of_dvd 2 hd2 with h1 | h2
      · omega
      · exact hp2 h2.symm
    simp [hodd, hmod]
  have hchi_pow : ∀ k : ℕ, chiSum (p ^ k) = if Even k then 1 else 0 := by
    intro k
    unfold chiSum
    rw [Nat.sum_divisors_prime_pow hp]
    have hterm : ∀ j, ZMod.χ₈' ((p ^ j : ℕ) : ZMod 8) = (-1 : ℤ) ^ j := by
      intro j
      rw [Nat.cast_pow, map_pow, hchi]
    simp_rw [hterm]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hk : Even k
      · have hns : ¬ Even (k + 1) := by rwa [Nat.even_add_one, not_not]
        rw [if_pos hk, if_neg hns, pow_succ, hk.neg_one_pow]
        norm_num
      · have hs : Even (k + 1) := by rwa [Nat.even_add_one]
        rw [if_neg hk, if_pos hs, hs.neg_one_pow]
        norm_num
  have hrec : ∀ k : ℕ, (posSolZ2 (p ^ k)).card = if Even k then 1 else 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | _ | k
      · simpa using card_posSolZ2_one
      · rw [pow_one]
        have hemp : posSolZ2 p = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz
          rw [mem_posSolZ2_iff, z2_norm_eq] at hz
          have hdvd := z2_inert_not_sq hp hp2 hmod z.re z.im (by rw [hz.1]; simp)
          obtain ⟨a, ha⟩ := hdvd.1
          obtain ⟨b, hb⟩ := hdvd.2
          rw [ha, hb] at hz
          have hppos : (0 : ℤ) < p := by exact_mod_cast hp.pos
          have hsq : (p : ℤ) * (a ^ 2 + 2 * b ^ 2) = 1 :=
            mul_left_cancel₀ hppos.ne' (by linarith [hz.1])
          have hpos : 0 < a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
          have hp2' : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
          nlinarith
        simp [hemp]
      · have hbij : (posSolZ2 (p ^ (k + 2))).card = (posSolZ2 (p ^ k)).card := by
          refine Finset.card_bij (fun z _ => (⟨z.re / p, z.im / p⟩ : Z2)) ?_ ?_ ?_
          · intro z hz
            rw [mem_posSolZ2_iff] at hz
            have hmod0 : (z.re ^ 2 + 2 * z.im ^ 2 : ℤ) % p = 0 := by
              rw [← z2_norm_eq, hz.1]
              have : (p : ℤ) ∣ ((p ^ (k + 2) : ℕ) : ℤ) := by
                exact_mod_cast dvd_pow_self p (by omega : k + 2 ≠ 0)
              exact Int.emod_eq_zero_of_dvd this
            obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := z2_inert_not_sq hp hp2 hmod z.re z.im hmod0
            have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            have hdiv_re : z.re / p = a := by rw [ha]; exact Int.mul_ediv_cancel_left a hp0
            have hdiv_im : z.im / p = b := by rw [hb]; exact Int.mul_ediv_cancel_left b hp0
            rw [mem_posSolZ2_iff, z2_norm_eq, hdiv_re, hdiv_im]
            have hppos : (0 : ℤ) < p := by exact_mod_cast hp.pos
            refine ⟨?_, ?_⟩
            · have h1 := hz.1
              rw [z2_norm_eq, ha, hb] at h1
              have h2 : ((p ^ (k + 2) : ℕ) : ℤ) = (p : ℤ) ^ 2 * ((p ^ k : ℕ) : ℤ) := by
                push_cast; ring
              rw [h2] at h1
              have hp2pos : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
              nlinarith
            · rcases hz.2 with hre | ⟨hre, him⟩
              · left; rw [ha] at hre; nlinarith
              · right
                have ha0 : a = 0 := by rw [ha] at hre; nlinarith
                rw [hb] at him
                exact ⟨ha0, by nlinarith⟩
          · intro z₁ hz₁ z₂ hz₂ heq
            rw [mem_posSolZ2_iff] at hz₁ hz₂
            have hd1 := z2_inert_not_sq hp hp2 hmod z₁.re z₁.im (by
              rw [← z2_norm_eq, hz₁.1]
              exact Int.emod_eq_zero_of_dvd (by exact_mod_cast dvd_pow_self p (by omega : k + 2 ≠ 0)))
            have hd2 := z2_inert_not_sq hp hp2 hmod z₂.re z₂.im (by
              rw [← z2_norm_eq, hz₂.1]
              exact Int.emod_eq_zero_of_dvd (by exact_mod_cast dvd_pow_self p (by omega : k + 2 ≠ 0)))
            have hre : z₁.re / p = z₂.re / p := congrArg Zsqrtd.re heq
            have him : z₁.im / p = z₂.im / p := congrArg Zsqrtd.im heq
            exact Zsqrtd.ext
              (by rw [← Int.mul_ediv_cancel' hd1.1, ← Int.mul_ediv_cancel' hd2.1, hre])
              (by rw [← Int.mul_ediv_cancel' hd1.2, ← Int.mul_ediv_cancel' hd2.2, him])
          · intro w hw
            rw [mem_posSolZ2_iff] at hw
            have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            have hppos : (0 : ℤ) < p := by exact_mod_cast hp.pos
            refine ⟨(p : Z2) * w, ?_, ?_⟩
            · rw [mem_posSolZ2_iff, Zsqrtd.norm_mul, Zsqrtd.norm_natCast, hw.1]
              refine ⟨by push_cast; ring, ?_⟩
              rcases hw.2 with hre | ⟨hre, him⟩
              · left
                simp only [Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
                nlinarith
              · right
                simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
                exact ⟨by rw [hre]; ring, by nlinarith⟩
            · ext
              · simp only [Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, mul_zero, zero_mul, add_zero]
                exact Int.mul_ediv_cancel_left w.re hp0
              · simp only [Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, mul_zero, zero_mul, add_zero]
                exact Int.mul_ediv_cancel_left w.im hp0
        rw [hbij, ih k (by omega)]
        simp [Nat.even_add]
  intro k
  rw [hrec k, hchi_pow k]
  split_ifs <;> simp

-- Prime power case 3: odd prime p with p % 8 = 1 or p % 8 = 3 (split)
private lemma z2_exists_split_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ π : Z2, Prime π ∧ π.norm = (p : ℤ) ∧ ¬ Associated π (star π) := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr hmod
  let k : ℤ := c.val
  have hkdvd : (p : ℤ) ∣ k ^ 2 + 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hkcast : (k : ZMod p) = c := by
      dsimp [k]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hkcast]
    linear_combination -hc
  have hprod : (p : Z2) ∣ (⟨k, 1⟩ : Z2) * (⟨k, -1⟩ : Z2) := by
    obtain ⟨m, hm⟩ := hkdvd
    refine ⟨(m : Z2), ?_⟩
    ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, Zsqrtd.re_intCast,
        Zsqrtd.im_intCast]
      linarith
    · simp only [Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, Zsqrtd.re_intCast,
        Zsqrtd.im_intCast]
      ring
  have hnot_prime : ¬ Prime (p : Z2) := by
    intro hpp
    rcases hpp.dvd_or_dvd hprod with ⟨w, hw⟩ | ⟨w, hw⟩
    · have him := congrArg Zsqrtd.im hw
      simp only [Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, zero_mul, add_zero] at him
      have hd1 : (p : ℤ) ∣ 1 := ⟨w.im, him⟩
      have hp2' : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
      have := Int.le_of_dvd (by norm_num) hd1
      omega
    · have him := congrArg Zsqrtd.im hw
      simp only [Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, zero_mul, add_zero] at him
      have hd1 : (p : ℤ) ∣ 1 := ⟨-w.im, by linarith⟩
      have hp2' : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
      have := Int.le_of_dvd (by norm_num) hd1
      omega
  have hnot_irr : ¬ Irreducible (p : Z2) := fun hi => hnot_prime (z2_irreducible_iff_prime.mp hi)
  have hnot_unit : ¬ IsUnit (p : Z2) := by
    rw [z2_isUnit_iff, Zsqrtd.norm_natCast]
    have := hp.two_le
    nlinarith
  rw [irreducible_iff] at hnot_irr
  push_neg at hnot_irr
  obtain ⟨π, β, hpEq, hπnu, hβnu⟩ := hnot_irr hnot_unit
  have hmul : π.norm.natAbs * β.norm.natAbs = p ^ 2 := by
    rw [← natAbs_norm_mul, ← hpEq, Zsqrtd.norm_natCast, Int.natAbs_mul, Int.natAbs_natCast, sq]
  have hπgt : 1 < π.norm.natAbs := by
    have h0 : π ≠ 0 := fun h => by rw [h, zero_mul] at hpEq; have := congrArg Zsqrtd.re hpEq; simp at this; exact hp.ne_zero (by exact_mod_cast this)
    have := (z2_norm_pos_iff π).mpr h0
    have := natAbs_norm_eq π
    have hne1 : π.norm ≠ 1 := fun h => hπnu ((z2_isUnit_iff π).mpr h)
    omega
  have hβgt : 1 < β.norm.natAbs := by
    have h0 : β ≠ 0 := fun h => by rw [h, mul_zero] at hpEq; have := congrArg Zsqrtd.re hpEq; simp at this; exact hp.ne_zero (by exact_mod_cast this)
    have := (z2_norm_pos_iff β).mpr h0
    have := natAbs_norm_eq β
    have hne1 : β.norm ≠ 1 := fun h => hβnu ((z2_isUnit_iff β).mpr h)
    omega
  have hπabs : π.norm.natAbs = p := by
    have hd : π.norm.natAbs ∣ p ^ 2 := ⟨β.norm.natAbs, hmul.symm⟩
    rw [Nat.dvd_prime_pow hp] at hd
    obtain ⟨j, hjle, hj⟩ := hd
    have hj1 : j = 1 := by
      rcases Nat.eq_zero_or_pos j with rfl | hjp
      · simp at hj; omega
      · by_contra hjne1
        have hj2 : j = 2 := by omega
        rw [hj2] at hj
        rw [hj] at hmul
        have : β.norm.natAbs = 1 := by nlinarith [hp.pos]
        omega
    simpa [hj1] using hj
  have hπnorm : π.norm = (p : ℤ) := by
    rw [← natAbs_norm_eq π, hπabs]
  have hπirr : Irreducible π := by
    rw [irreducible_iff]
    refine ⟨hπnu, fun a b hab => ?_⟩
    have hm : a.norm.natAbs * b.norm.natAbs = p := by
      rw [← natAbs_norm_mul, ← hab, hπabs]
    rcases hp.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hm.symm⟩ with ha1 | hap
    · left; rw [z2_isUnit_iff, ← natAbs_norm_eq a, ha1]; rfl
    · right
      have hb1 : b.norm.natAbs = 1 :=
        Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [hap] using hm)
      rw [z2_isUnit_iff, ← natAbs_norm_eq b, hb1]; rfl
  have hπprime : Prime π := z2_irreducible_iff_prime.mp hπirr
  have hnot_ass : ¬ Associated π (star π) := by
    rw [z2_associated_iff]
    rintro (h1 | h2)
    · have him : π.im = 0 := by
        have := congrArg Zsqrtd.im h1
        simp at this
        omega
      rw [z2_norm_eq, him] at hπnorm
      have hsq : π.re.natAbs * π.re.natAbs = p := by
        have h1 : ((π.re.natAbs * π.re.natAbs : ℕ) : ℤ) = (p : ℤ) := by
          rw [← Int.natAbs_mul, Int.natAbs_of_nonneg (mul_self_nonneg π.re)]
          nlinarith
        exact_mod_cast h1
      exact hp.not_isSquare ⟨π.re.natAbs, hsq.symm⟩
    · have hre : π.re = 0 := by
        have := congrArg Zsqrtd.re h2
        simp at this
        omega
      rw [z2_norm_eq, hre] at hπnorm
      have hev : 2 ∣ p := by
        have : (2 : ℤ) ∣ (p : ℤ) := ⟨π.im ^ 2, by linarith⟩
        exact_mod_cast this
      rcases hp.eq_one_or_self_of_dvd 2 hev with h1 | h2
      · omega
      · exact hp2 h2.symm
  exact ⟨π, hπprime, hπnorm, hnot_ass⟩

private lemma z2_norm_split_pow {p : ℕ} {π : Z2} (hπ : Prime π) (hπn : π.norm = (p : ℤ)) :
    ∀ k : ℕ, ∀ z : Z2, z.norm = (p ^ k : ℕ) →
      ∃ j : ℕ, j ≤ k ∧ Associated z (π ^ j * (star π) ^ (k - j)) := by
  intro k
  induction k with
  | zero =>
    intro z hz
    simp only [pow_zero, Nat.cast_one] at hz
    refine ⟨0, le_refl 0, ?_⟩
    simp only [Nat.sub_zero, pow_zero, mul_one]
    rcases (z2_norm_eq_one_iff z).mp hz with rfl | rfl
    · exact Associated.refl 1
    · exact (z2_associated_iff _ _).mpr (Or.inr (by simp))
  | succ k ih =>
    intro z hz
    have hmul : z * star z = (p : Z2) ^ (k + 1) := by
      rw [← Zsqrtd.norm_eq_mul_conj, hz]
      push_cast
      rfl
    have hπp : π ∣ (p : Z2) := by
      have hcast : (p : Z2) = (π.norm : Z2) := by
        rw [hπn]
        norm_cast
      rw [hcast, Zsqrtd.norm_eq_mul_conj]
      exact dvd_mul_right π (star π)
    have hπdvd : π ∣ z * star z := by
      rw [hmul, pow_succ]
      exact dvd_mul_of_dvd_right hπp _
    rcases hπ.dvd_or_dvd hπdvd with ⟨z', hz'⟩ | ⟨w, hw⟩
    · have hz'n : z'.norm = (p ^ k : ℕ) := by
        have h1 := congrArg Zsqrtd.norm hz'
        rw [Zsqrtd.norm_mul, hπn, hz] at h1
        have hp0 : (p : ℤ) ≠ 0 := by
          intro h0
          rw [h0] at hπn
          exact hπ.ne_zero ((z2_norm_eq_zero_iff π).mp hπn)
        have h2 : ((p ^ (k + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by
          push_cast; ring
        rw [h2] at h1
        exact mul_left_cancel₀ hp0 h1.symm
      obtain ⟨j, hjk, hass⟩ := ih z' hz'n
      refine ⟨j + 1, by omega, ?_⟩
      rw [hz', show k + 1 - (j + 1) = k - j by omega, pow_succ', mul_assoc]
      exact (Associated.refl π).mul_mul hass
    · have hst : z = star π * star w := by
        have := congrArg star hw
        simpa [star_mul, mul_comm] using this
      have hwn : (star w).norm = (p ^ k : ℕ) := by
        have h1 := congrArg Zsqrtd.norm hst
        rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hπn, hz] at h1
        have hp0 : (p : ℤ) ≠ 0 := by
          intro h0
          rw [h0] at hπn
          exact hπ.ne_zero ((z2_norm_eq_zero_iff π).mp hπn)
        have h2 : ((p ^ (k + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by
          push_cast; ring
        rw [h2] at h1
        exact mul_left_cancel₀ hp0 h1.symm
      obtain ⟨j, hjk, hass⟩ := ih (star w) hwn
      refine ⟨j, by omega, ?_⟩
      rw [hst, show k + 1 - j = (k - j) + 1 by omega, pow_succ', ← mul_left_comm]
      exact (Associated.refl (star π)).mul_mul hass

private lemma card_posSolZ2_split_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : p % 8 = 1 ∨ p % 8 = 3) (k : ℕ) :
    ((posSolZ2 (p ^ k)).card : ℤ) = chiSum (p ^ k) := by
  obtain ⟨π, hπ, hπn, hnot_ass⟩ := z2_exists_split_prime hp hp2 hmod
  have hstne : star π ≠ 0 := by
    intro h0
    have := congrArg Zsqrtd.norm h0
    rw [Zsqrtd.norm_conj, Zsqrtd.norm_zero, hπn] at this
    exact hp.ne_zero (by exact_mod_cast this)
  have hterm_norm : ∀ j : ℕ, j ≤ k → (π ^ j * (star π) ^ (k - j)).norm = (p ^ k : ℕ) := by
    intro j hj
    rw [Zsqrtd.norm_mul]
    change Zsqrtd.normMonoidHom (π ^ j) * Zsqrtd.normMonoidHom ((star π) ^ (k - j)) = _
    rw [map_pow, map_pow]
    change π.norm ^ j * (star π).norm ^ (k - j) = _
    rw [Zsqrtd.norm_conj, hπn, ← pow_add, Nat.add_sub_of_le hj]
    push_cast; rfl
  have hterm_ne : ∀ j : ℕ, j ≤ k → π ^ j * (star π) ^ (k - j) ≠ 0 := by
    intro j hj h0
    have := congrArg Zsqrtd.norm h0
    rw [hterm_norm j hj, Zsqrtd.norm_zero] at this
    exact (pow_ne_zero k hp.ne_zero) (by exact_mod_cast this)
  have hcard : (posSolZ2 (p ^ k)).card = k + 1 := by
    rw [← Finset.card_range (k + 1)]
    symm
    refine Finset.card_bij (fun j _ => canonZ2 (π ^ j * (star π) ^ (k - j))) ?_ ?_ ?_
    · intro j hj
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mem_posSolZ2_iff, canonZ2_norm]
      exact ⟨hterm_norm j hjle, posZ2_canonZ2 (hterm_ne j hjle)⟩
    · intro i hi j hj heq
      have hile : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hass : Associated (π ^ i * (star π) ^ (k - i)) (π ^ j * (star π) ^ (k - j)) :=
        (canonZ2_eq_iff (hterm_ne i hile) (hterm_ne j hjle)).mp heq
      by_contra hne
      have hlt_contra : ∀ a b : ℕ, a < b → b ≤ k →
          Associated (π ^ a * (star π) ^ (k - a)) (π ^ b * (star π) ^ (k - b)) → False := by
        intro a b hab hbk hass'
        have h1 : π ^ a * (star π) ^ (k - a) =
            (π ^ a * (star π) ^ (k - b)) * (star π) ^ (b - a) := by
          rw [mul_assoc, ← pow_add, show k - b + (b - a) = k - a by omega]
        have h2 : π ^ b * (star π) ^ (k - b) =
            (π ^ a * (star π) ^ (k - b)) * π ^ (b - a) := by
          rw [mul_right_comm, ← pow_add, show a + (b - a) = b by omega]
        rw [h1, h2] at hass'
        have hne_fac : π ^ a * (star π) ^ (k - b) ≠ 0 :=
          mul_ne_zero (pow_ne_zero a hπ.ne_zero) (pow_ne_zero (k - b) hstne)
        have hpow_ass : Associated ((star π) ^ (b - a)) (π ^ (b - a)) :=
          z2_associated_of_mul_left hne_fac hass'
        have hπdvd : π ∣ (star π) ^ (b - a) :=
          dvd_trans (dvd_pow_self π (by omega : b - a ≠ 0)) hpow_ass.symm.dvd
        have hπdvd_st : π ∣ star π := hπ.dvd_of_dvd_pow hπdvd
        obtain ⟨u, hu⟩ := hπdvd_st
        have hun : u.norm = 1 := by
          have hn := congrArg Zsqrtd.norm hu
          rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hπn] at hn
          have hppos : (0 : ℤ) < p := by exact_mod_cast hp.pos
          nlinarith
        exact hnot_ass ⟨((z2_isUnit_iff u).mpr hun).unit, by simpa using hu.symm⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt_contra i j hlt hjle hass
      · exact hlt_contra j i hgt hile hass.symm
    · intro z hz
      rw [mem_posSolZ2_iff] at hz
      obtain ⟨j, hjle, hass⟩ := z2_norm_split_pow hπ hπn k z hz.1
      have hzne : z ≠ 0 := fun h0 => by
        rw [h0, Zsqrtd.norm_zero] at hz
        exact pow_ne_zero k hp.ne_zero (by exact_mod_cast hz.1.symm)
      refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjle), ?_⟩
      rw [← canonZ2_of_posZ2 hz.2]
      exact (canonZ2_eq_iff (hterm_ne j hjle) hzne).mpr hass.symm
  rw [hcard]
  unfold chiSum
  rw [Nat.sum_divisors_prime_pow hp]
  have hchi : ZMod.χ₈' (p : ZMod 8) = 1 := by
    rw [ZMod.χ₈'_nat_eq_if_mod_eight]
    have hodd : p % 2 ≠ 0 := by
      intro h0
      have hd2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.eq_one_or_self_of_dvd 2 hd2 with h1 | h2
      · omega
      · exact hp2 h2.symm
    simp [hodd, hmod]
  have hterm : ∀ j, ZMod.χ₈' ((p ^ j : ℕ) : ZMod 8) = 1 := by
    intro j
    rw [Nat.cast_pow, map_pow, hchi, one_pow]
  simp_rw [hterm]
  simp

private lemma card_posSolZ2_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((posSolZ2 (p ^ k)).card : ℤ) = chiSum (p ^ k) := by
  by_cases hp2 : p = 2
  · subst hp2; exact card_posSolZ2_two_pow k
  · by_cases hmod : p % 8 = 1 ∨ p % 8 = 3
    · exact card_posSolZ2_split_pow hp hp2 hmod k
    · exact card_posSolZ2_inert_pow hp hp2 hmod k

private lemma card_posSolZ2_eq_chiSum (r : ℕ) (hr : 0 < r) :
    ((posSolZ2 r).card : ℤ) = chiSum r := by
  induction r using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    rw [card_posSolZ2_one, chiSum_one]
    rfl
  | prime_pow p k hp _ =>
    exact card_posSolZ2_prime_pow hp k
  | coprime a b ha hb hcop iha ihb =>
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    rw [card_posSolZ2_mul ha0 hb0 hcop, Nat.cast_mul, iha ha0, ihb hb0, chiSum_mul ha0 hb0 hcop]

end OMA_a263998_H1

theorem OMA.solution : OMA.R_oeis_a263998_R1_H2_R1_H1_R1.H1 := by
  intro r hr
  rw [OMA_a263998_H1.card_filter_eq_card_solZ2,
    OMA_a263998_H1.card_solZ2_eq_two_mul_posSolZ2 hr, Nat.cast_mul, Nat.cast_ofNat,
    OMA_a263998_H1.card_posSolZ2_eq_chiSum r hr]
  rfl

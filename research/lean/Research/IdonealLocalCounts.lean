import Mathlib

/-!
# Local densities for the prime-square branch of the idoneal-number sieve

For an odd prime q, a residue r survives the quadratic obstruction if
r² + s² = 1 has no solution with s nonzero in the field of q elements.
Parametrizing the unit circle counts these residues exactly.
-/

namespace IdonealSquare

open Finset

variable {q : ℕ} [Fact q.Prime]

noncomputable def survivingResidues (q : ℕ) [Fact q.Prime] : Finset (ZMod q) := by
  classical
  exact univ.filter fun r => ¬ ∃ s : ZMod q, s ≠ 0 ∧ r ^ 2 + s ^ 2 = 1

private def abscissa (t : ZMod q) : ZMod q := (1 - t^2) / (1 + t^2)

private def parameters (q : ℕ) [Fact q.Prime] : Finset (ZMod q) :=
  univ.filter fun t => t ≠ 0 ∧ 1 + t^2 ≠ 0

private lemma two_nonzero (hq : 2 < q) : (2 : ZMod q) ≠ 0 := by
  change ((2 : ℕ) : ZMod q) ≠ 0
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) hq

private lemma distinct_signs {t : ZMod q} (hq : 2 < q) (ht : t ≠ 0) : t ≠ -t := by
  intro h
  apply mul_ne_zero (two_nonzero hq) ht
  linear_combination h

private lemma has_ordinate_iff (hq : 2 < q) (r : ZMod q) :
    (∃ s : ZMod q, s ≠ 0 ∧ r^2 + s^2 = 1) ↔ r ∈ (parameters q).image abscissa := by
  classical
  constructor
  · rintro ⟨s, hs, hc⟩
    have hden : 1 + r ≠ 0 := by
      intro h
      have hr : r = -1 := by linear_combination h
      rw [hr] at hc
      have hsq : s ^ 2 = 0 := by linear_combination hc
      exact hs ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hsq)
    let t := s / (1+r)
    have ht : t ≠ 0 := div_ne_zero hs hden
    have hnorm : (1 + t^2) * (1 + r) = 2 := by
      dsimp [t]
      field_simp
      linear_combination hc
    have htden : 1 + t^2 ≠ 0 := by
      intro h
      exact two_nonzero hq (by simpa [h] using hnorm.symm)
    refine mem_image.mpr ⟨t, by simpa [parameters] using And.intro ht htden, ?_⟩
    apply (div_eq_iff htden).mpr
    linear_combination -hnorm
  · intro h
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    obtain ⟨ht, hden⟩ : t ≠ 0 ∧ 1 + t^2 ≠ 0 := by simpa [parameters] using ht
    refine ⟨2*t / (1+t^2), div_ne_zero (mul_ne_zero (two_nonzero hq) ht) hden, ?_⟩
    dsimp [abscissa]
    field_simp
    ring

private lemma fiber_count (hq : 2 < q) {r : ZMod q}
    (hr : r ∈ (parameters q).image abscissa) :
    ((parameters q).filter fun t => abscissa t = r).card = 2 := by
  classical
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hr
  obtain ⟨hu0, hud⟩ : u ≠ 0 ∧ 1 + u^2 ≠ 0 := by simpa [parameters] using hu
  have heq : ((parameters q).filter fun t => abscissa t = abscissa u) = {u, -u} := by
    ext t
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨ht, h⟩
      obtain ⟨_, htd⟩ : t ≠ 0 ∧ 1 + t^2 ≠ 0 := by simpa [parameters] using ht
      have cross := (div_eq_div_iff htd hud).mp h
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      apply (mul_right_inj' (two_nonzero hq)).mp
      linear_combination -cross
    · rintro (rfl | rfl)
      · exact ⟨hu,rfl⟩
      · simp [parameters, abscissa, hu0, hud]
  rw [heq, card_pair (distinct_signs hq hu0)]

private lemma parameters_card (hq : 2 < q) :
    (parameters q).card = q - 1 - (if q % 4 = 3 then 0 else 2) := by
  classical
  let roots := (univ : Finset (ZMod q)).filter fun t => t^2 = -1
  have sub : roots ⊆ (univ : Finset (ZMod q)).erase 0 := by
    intro t ht
    have ht' : t^2 = -1 := by simpa [roots] using ht
    have ht0 : t ≠ 0 := by intro h; simp [h] at ht'
    simp [ht0]
  have hdiff : parameters q = (univ.erase 0) \ roots := by
    ext t
    simp [parameters, roots, eq_neg_iff_add_eq_zero, add_comm]
  have hroots : roots.card = if q % 4 = 3 then 0 else 2 := by
    split_ifs with h
    · refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
      intro t ht
      have hx : t^2 = -1 := by simpa [roots] using ht
      exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨t, by rw [← pow_two, hx]⟩) h
    · obtain ⟨u, hu⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr h
      have hsq : u^2 = -1 := by simpa [pow_two] using hu.symm
      have hu0 : u ≠ 0 := by intro he; simp [he] at hsq
      have hs : roots = {u, -u} := by
        ext t
        simp [roots, ← hsq, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hs, card_pair (distinct_signs hq hu0)]
  rw [hdiff, card_sdiff_of_subset sub, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, hroots]

theorem surviving_residues_card (hq : 2 < q) :
    (survivingResidues q).card = (q + (if q % 4 = 3 then 1 else 3)) / 2 := by
  classical
  let excluded := (parameters q).image abscissa
  have hcard : (parameters q).card = excluded.card * 2 := by
    rw [card_eq_sum_card_image abscissa (parameters q)]
    change (∑ r ∈ excluded, _) = _
    rw [sum_congr rfl (fun r hr => fiber_count hq hr)]
    simp [excluded]
  have heq : survivingResidues q = univ \ excluded := by
    ext r
    simp [survivingResidues, excluded, ← has_ordinate_iff hq]
  rw [heq, card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card]
  rw [parameters_card hq] at hcard
  split_ifs at * <;> omega

/-- Euler's representation criterion, as used in the A000926 catalog statement. -/
def IsIdoneal (n : ℕ) : Prop :=
  0 < n ∧ ¬ ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ n = a * b + b * c + c * a

private theorem no_small_divisor {p a q : ℕ} (hid : IsIdoneal (p ^ 2 - 1))
    (hqp : q < p) (ha : 0 < a) (haq : 2 * a < q) :
    ¬ q ∣ p ^ 2 - 1 + a ^ 2 := by
  rintro ⟨v, hv⟩
  have hvq : q < v := by
    by_contra! hvq
    have hle := Nat.mul_le_mul_left q hvq
    have hsq := Nat.pow_lt_pow_left hqp (by decide : 2 ≠ 0)
    nlinarith [Nat.sub_add_cancel (show 1 ≤ p ^ 2 by exact Nat.one_le_pow _ _ (by omega))]
  obtain ⟨b, rfl⟩ : ∃ b, q = a + b := ⟨q - a, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, v = a + c := ⟨v - a, by omega⟩
  exact hid.2 ⟨a, b, c, ha, by omega, by omega, by nlinarith⟩

/-- A square neighbor that is idoneal passes every local test below its base. -/
theorem idoneal_survives {p : ℕ} (hid : IsIdoneal (p^2 - 1)) (hq : 2 < q)
    (hqp : q < p) : (p : ZMod q) ∈ survivingResidues q := by
  classical
  simp only [survivingResidues, mem_filter, mem_univ, true_and]
  rintro ⟨s, hs, hcircle⟩
  have hpos : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  have forbid (t : ZMod q) (ht : t ≠ 0) (hsmall : 2 * t.val < q)
      (hc : (p : ZMod q)^2 + t^2 = 1) : False := by
    have hv : 0 < t.val := by
      by_contra! h
      apply ht
      rw [← ZMod.natCast_zmod_val t, show t.val = 0 by omega, Nat.cast_zero]
    apply no_small_divisor hid hqp hv hsmall
    apply (ZMod.natCast_eq_zero_iff ..).mp
    push_cast [Nat.cast_sub hpos]
    rw [ZMod.natCast_zmod_val]
    linear_combination hc
  by_cases half : 2 * s.val < q
  · exact forbid s hs half hcircle
  · let : NeZero s := ⟨hs⟩
    have hneg := ZMod.val_neg_of_ne_zero s
    obtain ⟨u, hu⟩ := (Fact.out : q.Prime).odd_of_ne_two (by omega)
    exact forbid (-s) (neg_ne_zero.mpr hs) (by omega) (by simpa using hcircle)

/-- For an odd base exceeding 16, the two neighboring halves are squarefree.
This is the square-neighbor case of the squarefree quotient in Kani's
classification, obtained directly from Euler's representation criterion. -/
theorem squarefree_neighbors {x : ℕ} (hbig : 16 < 2 * x + 1)
    (hid : IsIdoneal ((2 * x + 1)^2 - 1)) :
    Squarefree x ∧ Squarefree (x + 1) ∧ Squarefree (x * (x + 1)) := by
  have hn : (2 * x + 1)^2 - 1 = 4 * (x * (x + 1)) := by
    have h : (2 * x + 1)^2 = 4 * (x * (x + 1)) + 1 := by ring
    omega
  have factor (t : ℕ) (ht : t = x ∨ t = x + 1) : Squarefree t := by
    have hpos : 0 < t := by omega
    have hd : t ∣ x * (x + 1) := ht.elim (fun h => h ▸ dvd_mul_right ..) (fun h => h ▸ dvd_mul_left ..)
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r hr hdiv
    by_cases h2 : r = 2
    · subst r
      apply no_small_divisor hid (q := 16) (a := 4) hbig (by decide) (by decide)
      rw [hn]
      exact dvd_add (Nat.mul_dvd_mul_left 4 (hdiv.trans hd)) (by decide)
    · have hr3 : 3 ≤ r := by have := hr.two_le; omega
      have hbound : r*r ≤ t := Nat.le_of_dvd hpos hdiv
      apply no_small_divisor hid (q := r*r) (a := r) (by omega) (by omega) (by nlinarith)
      rw [hn, pow_two]
      exact dvd_add (dvd_mul_of_dvd_right (hdiv.trans hd) 4) dvd_rfl
  have hx := factor x (Or.inl rfl)
  have hx' := factor (x+1) (Or.inr rfl)
  exact ⟨hx, hx', (Nat.squarefree_mul (by simp)).mpr ⟨hx, hx'⟩⟩

#print axioms squarefree_neighbors
#print axioms idoneal_survives
#print axioms surviving_residues_card

end IdonealSquare

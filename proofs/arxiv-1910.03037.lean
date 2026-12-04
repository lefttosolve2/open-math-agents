import OMAStatements.S_arxiv_1910_03037
import Mathlib

namespace OMA.S_arxiv_1910_03037

variable {k : Type*} [Field k]

noncomputable def sqrtCoeff (f : PowerSeries k) : ℕ → k
  | 0 => 1
  | (n + 1) => (PowerSeries.coeff (n + 1) f -
      ∑ i : Fin n, sqrtCoeff f (i.val + 1) * sqrtCoeff f (n - i.val)) / 2
decreasing_by
  all_goals (have := i.isLt; omega)

lemma sqrt_sq (f : PowerSeries k) (hf : PowerSeries.constantCoeff f = 1) (h2 : (2 : k) ≠ 0) :
    PowerSeries.mk (sqrtCoeff f) * PowerSeries.mk (sqrtCoeff f) = f := by
  ext m
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]
  cases m with
  | zero =>
    have h0 : sqrtCoeff f 0 = 1 := by rw [sqrtCoeff]
    rw [Finset.sum_range_one, h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]; simp
  | succ n =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.sub_zero]
    have hmid : ∑ x ∈ Finset.range n, sqrtCoeff f (x + 1) * sqrtCoeff f (n + 1 - (x + 1)) =
        ∑ i : Fin n, sqrtCoeff f (i.val + 1) * sqrtCoeff f (n - i.val) := by
      rw [Fin.sum_univ_eq_sum_range (fun x => sqrtCoeff f (x + 1) * sqrtCoeff f (n - x))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show n + 1 - (x + 1) = n - x by omega]
    rw [hmid]
    have hs : sqrtCoeff f (n + 1) = (PowerSeries.coeff (n + 1) f -
      ∑ i : Fin n, sqrtCoeff f (i.val + 1) * sqrtCoeff f (n - i.val)) / 2 := by
      rw [sqrtCoeff]
    have h0 : sqrtCoeff f 0 = 1 := by rw [sqrtCoeff]
    rw [hs, h0]
    field_simp
    ring

end OMA.S_arxiv_1910_03037

open OMA.S_arxiv_1910_03037 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_03037.main := by
  intro k _ _ hchar
  dsimp only
  have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero hchar
  set red : (PowerSeries k)ˣ →* kˣ :=
    Units.map ((PowerSeries.constantCoeff (R := k)).toMonoidHom) with hred
  have hsurj : Function.Surjective red := by
    intro w
    refine ⟨Units.map (PowerSeries.C (R := k)).toMonoidHom w, ?_⟩
    ext
    simp [hred]
  have heq : (powMonoidHom 2 : (PowerSeries k)ˣ →* (PowerSeries k)ˣ).range =
      (powMonoidHom 2 : kˣ →* kˣ).range.comap red := by
    ext u
    simp only [MonoidHom.mem_range, powMonoidHom_apply, Subgroup.mem_comap]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨red v, by rw [map_pow]⟩
    · rintro ⟨w, hw⟩
      have hc : PowerSeries.constantCoeff (u : PowerSeries k) = (w : k) ^ 2 := by
        have := congrArg (fun x : kˣ => (x : k)) hw
        simp only [Units.val_pow_eq_pow_val, hred, Units.coe_map, MonoidHom.coe_coe,
          RingHom.toMonoidHom_eq_coe] at this
        exact this.symm
      set a : k := (w : k)
      have ha : a ≠ 0 := w.ne_zero
      set f : PowerSeries k := PowerSeries.C (a⁻¹ ^ 2) * (u : PowerSeries k) with hf
      have hf1 : PowerSeries.constantCoeff f = 1 := by
        rw [hf, map_mul, PowerSeries.constantCoeff_C, hc]; field_simp
      set G := PowerSeries.mk (sqrtCoeff f)
      have hG := sqrt_sq f hf1 h2
      set v0 : PowerSeries k := PowerSeries.C a * G
      have hv0 : v0 * v0 = (u : PowerSeries k) := by
        calc v0 * v0 = PowerSeries.C (a ^ 2) * (G * G) := by
              simp only [v0, map_pow]; ring
          _ = PowerSeries.C (a ^ 2) * (PowerSeries.C (a⁻¹ ^ 2) * (u : PowerSeries k)) := by
              rw [hG]
          _ = (u : PowerSeries k) := by
              rw [← mul_assoc, ← map_mul]
              rw [show a ^ 2 * a⁻¹ ^ 2 = 1 by field_simp, map_one, one_mul]
      have hunit : IsUnit v0 := isUnit_of_mul_isUnit_left (hv0 ▸ u.isUnit)
      refine ⟨hunit.unit, ?_⟩
      apply Units.ext
      rw [sq, Units.val_mul, IsUnit.unit_spec]
      exact hv0
  refine ⟨heq, ?_⟩
  rw [heq, Subgroup.index_comap_of_surjective _ hsurj, Subgroup.index_range]
  rw [Nat.card_eq_two_iff]
  have hm1 : (-1 : kˣ) ≠ 1 := by
    intro h
    have := congrArg (fun x : kˣ => (x : k)) h
    simp only [Units.val_neg, Units.val_one] at this
    exact Ring.neg_one_ne_one_of_char_ne_two hchar this
  refine ⟨⟨1, by simp⟩, ⟨-1, by simp⟩, ?_, ?_⟩
  · intro h; apply hm1; exact (congrArg Subtype.val h).symm
  · ext ⟨z, hz⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rw [MonoidHom.mem_ker, powMonoidHom_apply] at hz
    have hz' : (z : k) * (z : k) = 1 := by
      have := congrArg (fun x : kˣ => (x : k)) hz
      simpa [sq] using this
    rcases mul_self_eq_one_iff.mp hz' with h | h
    · left; apply Subtype.ext; exact Units.ext h
    · right; apply Subtype.ext; exact Units.ext (by simpa using h)

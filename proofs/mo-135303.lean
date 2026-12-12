import OMAStatements.S_mo_135303
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

open OMA.S_mo_135303

private lemma map_zero_of_add {R : Type*} [Ring R] {f : R → R}
    (hadd : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h : f 0 + f 0 = f 0 + 0 := by
    rw [← hadd 0 0, add_zero, add_zero]
  exact add_left_cancel h

private lemma map_neg_of_add {R : Type*} [Ring R] {f : R → R}
    (hadd : ∀ x y, f (x + y) = f x + f y) (x : R) : f (-x) = -f x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hadd, neg_add_cancel, map_zero_of_add hadd]

private lemma map_sub_of_add {R : Type*} [Ring R] {f : R → R}
    (hadd : ∀ x y, f (x + y) = f x + f y) (x y : R) : f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, hadd, map_neg_of_add hadd, ← sub_eq_add_neg]

private lemma map_two_mul_of_add {R : Type*} [Ring R] {f : R → R}
    (hadd : ∀ x y, f (x + y) = f x + f y) (x : R) : f (2 * x) = 2 * f x := by
  rw [two_mul, two_mul, hadd]

theorem OMA.solution : type_of% @OMA.S_mo_135303.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ d σ hdga a b hsa hda hsb hdb
    rcases hdga with ⟨hd_add, _, hσ_add, hσ_mul, hσ_inv, hdσ, hdd, hleib⟩
    have hsc33 : ∀ x : R, superComm 3 3 x x = x * x + x * x := fun x => by
      simp [superComm]
    have hsc35 : ∀ x y : R, superComm 3 5 x y = x * y + y * x := fun x y => by
      simp [superComm]
    have hmc : ∀ x y : R, masseyCube x y = x * y + y * x := fun x y => by
      simp [masseyCube, superComm]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmc, hd_add, hleib, hleib, hda, hsa, hsb, hdb, hsc33]
      noncomm_ring
    · rw [hmc, masseyTriple, hsa]
      noncomm_ring
    · intro b' hdb'
      refine ⟨?_, ?_⟩
      · rw [hmc, hmc, hsc35]
        noncomm_ring
      · rw [map_sub_of_add hd_add, hdb', hdb, sub_self]
    · intro w hsw
      have hσ_dw : σ (d w) = -d w := by
        have h1 := hdσ w
        rw [hsw] at h1
        have h2 := congrArg σ h1
        rw [map_neg_of_add hσ_add, hσ_inv] at h2
        exact h2
      have hd_a' : d (a + d w) = 0 := by
        rw [hd_add, hda, hdd, add_zero]
      have hσ_a' : σ (a + d w) = -(a + d w) := by
        rw [hσ_add, hsa, hσ_dw, neg_add]
      have hσ_b' : σ (b + 2 * (w * a - a * w + w * d w)) =
          -(b + 2 * (w * a - a * w + w * d w)) := by
        rw [hσ_add, map_two_mul_of_add hσ_add, hσ_add, map_sub_of_add hσ_add,
          hσ_mul, hσ_mul, hσ_mul, hsw, hsa, hsb, hσ_dw]
        noncomm_ring
      have hd_b' : d (b + 2 * (w * a - a * w + w * d w)) =
          superComm 3 3 (a + d w) (a + d w) := by
        rw [hd_add, map_two_mul_of_add hd_add, hd_add, map_sub_of_add hd_add,
          hleib, hleib, hleib, hdb, hsc33, hsc33, hda, hdd, hsw, hsa]
        noncomm_ring
      refine ⟨hσ_a', hd_a', hσ_b', hd_b', ?_⟩
      rw [hmc, hmc, hd_add, map_sub_of_add hd_add, map_two_mul_of_add hd_add,
        hd_add, map_sub_of_add hd_add,
        hleib, hleib, hleib, hleib, hleib, hleib, hleib, hleib,
        hσ_mul, hσ_mul, hsw, hsa, hsb, hda, hdd, hdb, hsc33]
      simp only [two_mul]
      noncomm_ring
  · intro R _ d σ hdga x y z u v hdx hdy hdz hdu hdv
    rcases hdga with ⟨hd_add, _, hσ_add, hσ_mul, hσ_inv, hdσ, hdd, hleib⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [masseyTriple, map_sub_of_add hd_add, hleib, hleib, hdσ, hdx,
        map_zero_of_add hσ_add, hσ_inv, hdv, hdu, hdz]
      noncomm_ring
    · intro u' v' hdu' hdv'
      refine ⟨?_, ?_, ?_⟩
      · rw [masseyTriple, masseyTriple]
        noncomm_ring
      · rw [map_sub_of_add hd_add, hdu', hdu, sub_self]
      · rw [map_sub_of_add hd_add, hdv', hdv, sub_self]
    · intro w
      refine ⟨?_, ?_⟩
      · rw [hd_add, hdu, hleib, hdy]
        noncomm_ring
      · rw [masseyTriple, masseyTriple, hσ_add, hleib, hdσ, hσ_inv, hdv]
        noncomm_ring
    · intro _ w
      refine ⟨?_, ?_⟩
      · rw [hd_add, hdv, hleib, hdσ, hdy, map_zero_of_add hσ_add, hσ_inv]
        noncomm_ring
      · rw [masseyTriple, masseyTriple, hleib, hdσ, hdu, hσ_mul, hσ_inv]
        noncomm_ring
  · intro R _
    refine ⟨?_, ?_⟩
    · intro x y z
      simp only [superComm]
      change (x * (y * z + z * y) - (y * z + z * y) * x) +
        (y * (z * x + x * z) - (z * x + x * z) * y) +
        (z * (x * y + y * x) - (x * y + y * x) * z) = 0
      noncomm_ring
    · intro d σ hdga x y hsx hsy
      rcases hdga with ⟨hd_add, _, _, _, _, _, _, hleib⟩
      change d (x * y + y * x) = (d x * y - y * d x) - (x * d y - d y * x)
      rw [hd_add, hleib, hleib, hsx, hsy]
      noncomm_ring
  · intro R _ d₃ hder t u hdt
    rcases hder with ⟨hd_add, hleib⟩
    have hpow : ∀ k : ℕ, d₃ (t ^ (k + 1)) = ((k + 1 : ℕ) : R) * t ^ k * u := by
      intro k
      induction k with
      | zero =>
        simp [hdt]
      | succ k ih =>
        rw [pow_succ, hleib, ih, hdt, pow_succ]
        push_cast
        ring
    refine ⟨hpow, ?_⟩
    intro M _ d₅ hvan k
    have hmul : d₃ (t ^ (k + 1)) = (k + 1) • (t ^ k * u) := by
      rw [hpow k, nsmul_eq_mul, mul_assoc]
    have h0 := hvan (t ^ (k + 1))
    rw [hmul, map_nsmul] at h0
    exact h0

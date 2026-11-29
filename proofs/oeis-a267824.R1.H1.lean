import OMAReductions.R_oeis_a267824_R1
import Mathlib.RingTheory.Nilpotent.Basic

-- Step H1 of reduction oeis-a267824.R1 (reductions/oeis-a267824.R1.lean)
-- Credit: @julianibarz

open scoped BigOperators

namespace OMA.H1Aux

def residues (p : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (p ^ 2)).filter (fun j => ¬ p ∣ j)

lemma mem_residues {p j : ℕ} :
    j ∈ residues p ↔ (1 ≤ j ∧ j < p ^ 2) ∧ ¬ p ∣ j := by
  simp [residues]

lemma reflect_mem {p j : ℕ} (hj : j ∈ residues p) : p ^ 2 - j ∈ residues p := by
  obtain ⟨⟨hj1, hj2⟩, hjp⟩ := mem_residues.mp hj
  refine mem_residues.mpr ⟨⟨by omega, by omega⟩, ?_⟩
  intro h
  apply hjp
  have hsub := Nat.dvd_sub (dvd_pow_self p (by decide : 2 ≠ 0)) h
  rwa [Nat.sub_sub_self hj2.le] at hsub

-- The representatives are exactly the units modulo p². Inversion and multiplication
-- by 2 permute them, so the inverse-square sum equals four times itself.
lemma inverseSquareSum (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (∑ j ∈ residues p, ((j : ZMod (p ^ 2))⁻¹) ^ 2) = 0 := by
  classical
  let N := p ^ 2
  change (∑ j ∈ residues p, ((j : ZMod N)⁻¹) ^ 2) = 0
  let : NeZero N := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : Fact (1 < N) := ⟨one_lt_pow₀ hp.one_lt (by decide : 2 ≠ 0)⟩
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime 2
    ((hp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (by omega : 0 < 2) hd
      omega).symm.pow_right 2)
  have h3 : IsUnit (3 : ZMod N) := by
    change IsUnit ((3 : ℕ) : ZMod N)
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
    intro hd
    have := Nat.le_of_dvd (by omega : 0 < 3) hd
    omega
  have hsum : (∑ j ∈ residues p, ((j : ZMod N)⁻¹) ^ 2) =
      ∑ v : (ZMod N)ˣ, ((v : ZMod N)⁻¹) ^ 2 := by
    symm
    refine Finset.sum_bij (fun v _ => (v : ZMod N).val) ?_ ?_ ?_ ?_
    · intro v _
      refine mem_residues.mpr ⟨⟨?_, ZMod.val_lt _⟩, ?_⟩
      · have hv : (v : ZMod N) ≠ 0 := v.isUnit.ne_zero
        have := mt (ZMod.val_eq_zero _).mp hv
        omega
      · exact (hp.coprime_iff_not_dvd.mp
          ((Nat.coprime_pow_right_iff (by decide : 0 < 2) _ p).mp
            (ZMod.val_coe_unit_coprime v)).symm)
    · intro v _ w _ h
      apply Units.ext
      rw [← ZMod.natCast_zmod_val (v : ZMod N), ← ZMod.natCast_zmod_val (w : ZMod N), h]
    · intro j hj
      have hj' := mem_residues.mp hj
      refine ⟨ZMod.unitOfCoprime j ((hp.coprime_iff_not_dvd.mpr hj'.2).symm.pow_right 2),
        Finset.mem_univ _, ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hj'.1.2]
    · intro v _
      rw [ZMod.natCast_zmod_val]
  rw [hsum]
  let f : (ZMod N)ˣ → ZMod N := fun v => (v : ZMod N) ^ 2
  have hinv : (∑ v : (ZMod N)ˣ, ((v : ZMod N)⁻¹) ^ 2) = ∑ v, f v := by
    simpa [f] using Equiv.sum_comp (Equiv.inv ((ZMod N)ˣ)) f
  rw [hinv]
  have hmul : (∑ v, f (u * v)) = ∑ v, f v := Equiv.sum_comp (Equiv.mulLeft u) f
  have hfactor : ∀ v, f (u * v) = 4 * f v := by
    intro v
    simp only [f, Units.val_mul, u, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
    ring
  simp_rw [hfactor, ← Finset.mul_sum] at hmul
  have hz : (3 : ZMod N) * (∑ v, f v) = 0 := by
    linear_combination hmul
  exact h3.mul_left_cancel (hz.trans (mul_zero _).symm)

lemma prod_one_add_sq_zero {R α : Type*} [CommRing R] (s : Finset α) (t : R)
    (ht : t ^ 2 = 0) (f : α → R) :
    (∏ j ∈ s, (1 + t * f j)) = 1 + t * ∑ j ∈ s, f j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih =>
    rw [Finset.prod_cons, Finset.sum_cons, ih]
    linear_combination f j * (∑ i ∈ s, f i) * ht

lemma prod_one_add_dvd {R α : Type*} [CommRing R] (s : Finset α) (t : R)
    (f : α → R) : t ∣ (∏ j ∈ s, (1 + t * f j)) - 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨f j + b + t * f j * b, ?_⟩
    rw [Finset.prod_cons, show (∏ i ∈ s, (1 + t * f i)) = 1 + t * b by
      linear_combination hb]
    ring

lemma prod_reflect (p : ℕ) {R : Type*} [CommMonoid R] (f : ℕ → R) :
    (∏ j ∈ residues p, f (p ^ 2 - j)) = ∏ j ∈ residues p, f j := by
  have hinvol : ∀ j ∈ residues p, p ^ 2 - (p ^ 2 - j) = j := by
    intro j hj
    exact Nat.sub_sub_self (mem_residues.mp hj).1.2.le
  refine Finset.prod_bij (fun j _ => p ^ 2 - j) (fun _ hj => reflect_mem hj)
    ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj h
    rw [← hinvol i hi, h, hinvol j hj]
  · intro j hj
    exact ⟨p ^ 2 - j, reflect_mem hj, hinvol j hj⟩

lemma product_congr (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (∏ j ∈ residues p, (p ^ 2 + j)) ≡ (∏ j ∈ residues p, j) [MOD (p ^ 2) ^ 3] := by
  classical
  let N := p ^ 2
  let R := ZMod (N ^ 3)
  let K := ZMod N
  let t : R := (N : R)
  let k : R →+* K := ZMod.castHom (dvd_pow_self N (by decide : 3 ≠ 0)) K
  let : NeZero (N ^ 3) := ⟨pow_ne_zero _ (pow_ne_zero _ hp.ne_zero)⟩
  have ht : t ^ 3 = 0 := by
    change ((N : ZMod (N ^ 3)) ^ 3) = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hkill (x : R) (hx : k x = 0) : t ^ 2 * x = 0 := by
    have hx' : k ((ZMod.val x : ℕ) : R) = 0 := by rwa [ZMod.natCast_zmod_val]
    rw [map_natCast] at hx'
    obtain ⟨b, hb⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hx'
    rw [← ZMod.natCast_zmod_val x, hb, Nat.cast_mul]
    change t ^ 2 * (t * (b : R)) = 0
    rw [← mul_assoc, ← pow_succ, ht, zero_mul]
  have h2 : IsUnit (2 : R) := by
    change IsUnit ((2 : ℕ) : ZMod ((p ^ 2) ^ 3))
    rw [← pow_mul]
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2 * 3)).mpr
    intro hd
    have := Nat.le_of_dvd (by omega : 0 < 2) hd
    omega
  let a : ℕ → R := fun j => (j : R)⁻¹
  have ha (j : ℕ) (hj : j ∈ residues p) : (j : R) * a j = 1 := by
    exact ZMod.coe_mul_inv_eq_one j
      (((hp.coprime_iff_not_dvd.mpr (mem_residues.mp hj).2).symm.pow_right 2).pow_right 3)
  let b : ℕ → R := fun j => ((N - j : ℕ) : R)⁻¹
  have hb (j : ℕ) (hj : j ∈ residues p) : ((N - j : ℕ) : R) * b j = 1 := by
    exact ha (N - j) (reflect_mem hj)
  have hjr (j : ℕ) (hj : j ∈ residues p) :
      (j : R) + ((N - j : ℕ) : R) = t := by
    rw [← Nat.cast_add, Nat.add_sub_of_le (mem_residues.mp hj).1.2.le]
  have htK : k t = 0 := by
    change k (N : R) = 0
    rw [map_natCast, ZMod.natCast_self]
  have hab (j : ℕ) (hj : j ∈ residues p) : a j + b j = t * (a j * b j) := by
    linear_combination -b j * ha j hj - a j * hb j hj + (a j * b j) * hjr j hj
  have hsum : k (∑ j ∈ residues p, a j * b j) = 0 := by
    rw [map_sum]
    calc
      (∑ j ∈ residues p, k (a j * b j)) =
          ∑ j ∈ residues p, -((j : K)⁻¹) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        have hka : k (a j) = (j : K)⁻¹ := by
          have h := congrArg k (ha j hj)
          rw [map_mul, map_natCast, map_one] at h
          exact (ZMod.inv_eq_of_mul_eq_one _ _ _ h).symm
        have hkadd := congrArg k (hab j hj)
        rw [map_add, map_mul, htK, zero_mul] at hkadd
        rw [map_mul, show k (b j) = -k (a j) by
          linear_combination hkadd, hka]
        ring
      _ = 0 := by rw [Finset.sum_neg_distrib, inverseSquareSum p hp h5, neg_zero]
  -- Multiplying the normalized product by its reflected copy removes the linear term.
  let r : R := ∏ j ∈ residues p, (1 + t * a j)
  have hr2 : r ^ 2 = 1 := by
    have hpair (j : ℕ) (hj : j ∈ residues p) :
        (1 + t * a j) * (1 + t * b j) = 1 + (2 * t ^ 2) * (a j * b j) := by
      linear_combination t * hab j hj
    have hsq : (2 * t ^ 2) ^ 2 = 0 := by linear_combination 4 * t * ht
    calc
      r ^ 2 = (∏ j ∈ residues p, (1 + t * a j)) *
          ∏ j ∈ residues p, (1 + t * b j) := by
        change r ^ 2 = r * ∏ j ∈ residues p, (1 + t * a (N - j))
        rw [prod_reflect p (fun j => 1 + t * a j), pow_two]
      _ = ∏ j ∈ residues p, (1 + (2 * t ^ 2) * (a j * b j)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl hpair
      _ = 1 := by
        rw [prod_one_add_sq_zero _ _ hsq, mul_assoc, hkill _ hsum, mul_zero, add_zero]
  have hr : r = 1 := by
    obtain ⟨c, hc⟩ := prod_one_add_dvd (residues p) t a
    have hn : IsNilpotent (r - 1) := by
      change r - 1 = t * c at hc
      refine ⟨3, ?_⟩
      rw [hc, mul_pow, ht, zero_mul]
    have hu : IsUnit (r + 1) := by
      rw [show r + 1 = (r - 1) + 2 by ring]
      exact hn.isUnit_add_right_of_commute h2 (Commute.all _ _)
    have hz : (r - 1) * (r + 1) = 0 := by linear_combination hr2
    exact sub_eq_zero.mp (hu.mul_right_cancel (hz.trans (zero_mul _).symm))
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  change (↑(∏ j ∈ residues p, (N + j)) : ZMod (N ^ 3)) =
    (↑(∏ j ∈ residues p, j) : ZMod (N ^ 3))
  rw [Nat.cast_prod, Nat.cast_prod]
  simp only [Nat.cast_add]
  calc
    (∏ j ∈ residues p, (t + (j : R))) =
        ∏ j ∈ residues p, ((j : R) * (1 + t * a j)) := by
      apply Finset.prod_congr rfl
      intro j hj
      linear_combination -t * ha j hj
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      change (∏ j ∈ residues p, (j : R)) * r = _
      rw [hr, mul_one]

end OMA.H1Aux

open OMA.R_oeis_a267824_R1 OMA.H1Aux

theorem OMA.solution : OMA.R_oeis_a267824_R1.H1 := by
  intro p hp h5
  let P := ∏ j ∈ residues p, j
  have hid := choose_mul_step_identity p p hp.pos hp.pos
  rw [← pow_two] at hid
  have hprod := product_congr p hp h5
  rw [← pow_mul] at hprod
  have hcop : Nat.Coprime (p ^ 6) P := by
    refine Nat.Coprime.prod_right fun j hj => ?_
    exact (hp.coprime_iff_not_dvd.mpr (mem_residues.mp hj).2).pow_left _
  apply Nat.ModEq.cancel_left_of_coprime hcop
  change P * (2 * p ^ 2 - 1).choose (p ^ 2 - 1) =
    (2 * p - 1).choose (p - 1) * ∏ j ∈ residues p, (p ^ 2 + j) at hid
  rw [hid, mul_comm P]
  exact hprod.mul_left _

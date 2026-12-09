import OMAStatements.S_mo_513441

/-!
Proof of `OMA.S_mo_513441.main` (MathOverflow 513441): complete classification of isomorphisms
between twisted Chevalley groups of type `A_{m-1}` and untwisted symplectic groups of type `C_ℓ`
(for `θ = id`, `m = 2ℓ`) as well as necessary and sufficient isomorphism criteria between
twisted Chevalley groups of type `A_ℓ` across intermediate weight lattices (for order-2 `θ`).
-/

namespace OMA.P_mo_513441

open scoped Matrix
open OMA.S_mo_513441

abbrev SL (R : Type*) [CommRing R] (m : ℕ) := Matrix.SpecialLinearGroup (Fin m) R

-- -----------------------------------------------------------------------------
-- Section 1: Basic matrix identities and exact subgroup membership
-- -----------------------------------------------------------------------------

lemma J_mat_apply (R : Type*) [CommRing R] (m : ℕ) (i j : Fin m) :
    J_mat R m i j = if i.val + j.val + 1 = m then (-1 : R) ^ i.val else 0 := rfl

lemma J_std_apply (R : Type*) [CommRing R] (ℓ : ℕ) (i j : Fin (2 * ℓ)) :
    J_std R ℓ i j = if i.val + ℓ = j.val then 1 else if j.val + ℓ = i.val then -1 else 0 := rfl

lemma smul_J_mat_inj {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) {u v : R}
    (h : u • J_mat R m = v • J_mat R m) : u = v := by
  have := congr_fun (congr_fun h ⟨0, hm⟩) ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  simp only [Matrix.smul_apply, smul_eq_mul, J_mat_apply, pow_zero] at this
  have h1 : m - 1 + 1 = m := by omega
  simpa [h1] using this

lemma smul_J_std_inj {R : Type*} [CommRing R] {ℓ : ℕ} (hℓ : 0 < ℓ) {u v : R}
    (h : u • J_std R ℓ = v • J_std R ℓ) : u = v := by
  have := congr_fun (congr_fun h ⟨0, by omega⟩) ⟨ℓ, by omega⟩
  simp only [Matrix.smul_apply, smul_eq_mul, J_std_apply] at this
  have h1 : 0 + ℓ = ℓ := zero_add ℓ
  simpa [h1] using this

lemma smul_one_inj {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) {u v : R}
    (h : u • (1 : Matrix (Fin m) (Fin m) R) = v • 1) : u = v := by
  have := congr_fun (congr_fun h ⟨0, hm⟩) ⟨0, hm⟩
  simpa using this

lemma J_mat_mul_transpose (R : Type*) [CommRing R] (m : ℕ) :
    J_mat R m * (J_mat R m)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, J_mat_apply, Matrix.one_apply]
  let k : Fin m := ⟨m - 1 - i.val, by omega⟩
  rw [Finset.sum_eq_single k]
  · have hik : i.val + k.val + 1 = m := by dsimp [k]; omega
    by_cases hij : i = j
    · subst hij
      simp only [hik, ↓reduceIte, ← mul_pow, neg_one_mul, neg_neg, one_pow]
    · have hjk : j.val + k.val + 1 ≠ m := by
        dsimp [k]
        intro h
        apply hij
        ext
        omega
      simp [hik, hjk, hij]
  · intro b _ hbk
    have hib : i.val + b.val + 1 ≠ m := by
      intro h
      apply hbk
      ext
      dsimp [k]
      omega
    simp [hib]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

lemma J_std_mul_transpose (R : Type*) [CommRing R] (ℓ : ℕ) :
    J_std R ℓ * (J_std R ℓ)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, J_std_apply, Matrix.one_apply]
  by_cases hi : i.val < ℓ
  · let k : Fin (2 * ℓ) := ⟨i.val + ℓ, by omega⟩
    rw [Finset.sum_eq_single k]
    · have h1 : i.val + ℓ = k.val := rfl
      by_cases hij : i = j
      · subst hij; simp [h1]
      · have h2 : j.val + ℓ ≠ k.val := by dsimp [k]; intro h; apply hij; ext; omega
        have h3 : k.val + ℓ ≠ j.val := by dsimp [k]; omega
        simp [h1, h2, h3, hij]
    · intro b _ hbk
      have h1 : i.val + ℓ ≠ b.val := by intro h; apply hbk; ext; exact h.symm
      have h2 : b.val + ℓ ≠ i.val := by omega
      simp [h1, h2]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · let k : Fin (2 * ℓ) := ⟨i.val - ℓ, by omega⟩
    rw [Finset.sum_eq_single k]
    · have h1 : i.val + ℓ ≠ k.val := by dsimp [k]; omega
      have h2 : k.val + ℓ = i.val := by dsimp [k]; omega
      by_cases hij : i = j
      · subst hij; simp [h1, h2]
      · have h3 : j.val + ℓ ≠ k.val := by dsimp [k]; omega
        have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp [h1, h2, h3, hij, hij']
    · intro b _ hbk
      have h1 : i.val + ℓ ≠ b.val := by omega
      have h2 : b.val + ℓ ≠ i.val := by intro h; apply hbk; ext; dsimp [k]; omega
      simp [h1, h2]
    · intro hk; exact absurd (Finset.mem_univ k) hk

lemma J_std_transpose (R : Type*) [CommRing R] (ℓ : ℕ) :
    (J_std R ℓ)ᵀ = - J_std R ℓ := by
  ext i j
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact Fin.elim0 i
  · simp only [Matrix.transpose_apply, Matrix.neg_apply, J_std_apply]
    split_ifs <;> first | omega | ring

lemma inv_pow_eq_one {R : Type*} [CommRing R] {d : ℕ} (hd : 0 < d) {u : R} (hu : u ^ d = 1) :
    (u ^ (d - 1)) ^ d = 1 ∧ u * u ^ (d - 1) = 1 ∧ u ^ (d - 1) * u = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, hu, one_pow]
  · rw [← pow_succ', Nat.sub_add_cancel hd, hu]
  · rw [← pow_succ, Nat.sub_add_cancel hd, hu]

lemma SL_inv_mul_val {R : Type*} [CommRing R] {m : ℕ} (a : SL R m) :
    (a⁻¹ : SL R m).val * a.val = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl

lemma SL_mul_inv_val {R : Type*} [CommRing R] {m : ℕ} (a : SL R m) :
    a.val * (a⁻¹ : SL R m).val = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl

lemma mem_Z_d_iff {R : Type*} [CommRing R] {m d : ℕ} (hd : 0 < d) (g : SL R m) :
    g ∈ Z_d R m d ↔ ∃ u : R, u ^ d = 1 ∧ g.val = u • (1 : Matrix (Fin m) (Fin m) R) := by
  constructor
  · intro hg
    let H : Subgroup (SL R m) :=
      { carrier := {x | ∃ u : R, u ^ d = 1 ∧ x.val = u • (1 : Matrix (Fin m) (Fin m) R)}
        one_mem' := ⟨1, one_pow d, by simp⟩
        mul_mem' := by
          rintro a b ⟨u, hu, ha⟩ ⟨v, hv, hb⟩
          exact ⟨u * v, by rw [mul_pow, hu, hv, mul_one], by
            rw [Matrix.SpecialLinearGroup.coe_mul, ha, hb, Matrix.smul_mul, Matrix.mul_smul,
              one_mul, smul_smul, mul_comm]⟩
        inv_mem' := by
          rintro a ⟨u, hu, ha⟩
          obtain ⟨hpow, hmul, hmul'⟩ := inv_pow_eq_one hd hu
          refine ⟨u ^ (d - 1), hpow, ?_⟩
          have h1 : a.val * (u ^ (d - 1) • (1 : Matrix (Fin m) (Fin m) R)) = 1 := by
            rw [ha, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, hmul, one_smul]
          calc (a⁻¹ : SL R m).val = (a⁻¹ : SL R m).val * 1 := (mul_one _).symm
            _ = (a⁻¹ : SL R m).val * (a.val * (u ^ (d - 1) • 1)) := by rw [h1]
            _ = ((a⁻¹ : SL R m).val * a.val) * (u ^ (d - 1) • 1) := by rw [Matrix.mul_assoc]
            _ = u ^ (d - 1) • 1 := by rw [SL_inv_mul_val, one_mul] }
    have : H.Normal :=
      ⟨by
        rintro a ⟨u, hu, ha⟩ x
        refine ⟨u, hu, ?_⟩
        simp only [Matrix.SpecialLinearGroup.coe_mul, ha, Matrix.mul_smul, Matrix.smul_mul,
          mul_one, SL_mul_inv_val]⟩
    have hle : Z_d R m d ≤ H := Subgroup.normalClosure_le_normal (fun _ hx => hx)
    exact hle hg
  · intro h
    exact Subgroup.subset_normalClosure h

lemma map_coe_mul {R : Type*} [CommRing R] {m : ℕ} (θ : R ≃+* R) (a b : SL R m) :
    ((a * b).val.map θ) = (a.val.map θ) * (b.val.map θ) := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.map_mul]

lemma map_coe_inv_mul {R : Type*} [CommRing R] {m : ℕ} (θ : R ≃+* R) (a : SL R m) :
    ((a⁻¹ : SL R m).val.map θ) * (a.val.map θ) = 1 := by
  have := map_coe_mul θ a⁻¹ a
  rw [inv_mul_cancel] at this
  simpa using this.symm

lemma map_coe_mul_inv {R : Type*} [CommRing R] {m : ℕ} (θ : R ≃+* R) (a : SL R m) :
    (a.val.map θ) * ((a⁻¹ : SL R m).val.map θ) = 1 := by
  have := map_coe_mul θ a a⁻¹
  rw [mul_inv_cancel] at this
  simpa using this.symm

lemma mem_FullFixedSL_iff {R : Type*} [CommRing R] {m : ℕ} {θ : R ≃+* R} (g : SL R m) :
    g ∈ FullFixedSL R m θ ↔ (g.val.map θ)ᵀ * J_mat R m * g.val = J_mat R m := by
  constructor
  · intro hg
    let H : Subgroup (SL R m) :=
      { carrier := {x | (x.val.map θ)ᵀ * J_mat R m * x.val = J_mat R m}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb
          change ((a * b).val.map θ)ᵀ * J_mat R m * (a * b).val = J_mat R m
          rw [map_coe_mul, Matrix.transpose_mul, Matrix.SpecialLinearGroup.coe_mul]
          calc (b.val.map θ)ᵀ * (a.val.map θ)ᵀ * J_mat R m * (a.val * b.val)
              = (b.val.map θ)ᵀ * ((a.val.map θ)ᵀ * J_mat R m * a.val) * b.val := by
                simp only [Matrix.mul_assoc]
            _ = (b.val.map θ)ᵀ * J_mat R m * b.val := by rw [ha]
            _ = J_mat R m := hb
        inv_mem' := by
          intro a ha
          change ((a⁻¹ : SL R m).val.map θ)ᵀ * J_mat R m * (a⁻¹ : SL R m).val = J_mat R m
          have hL : ((a⁻¹ : SL R m).val.map θ)ᵀ * (a.val.map θ)ᵀ = 1 := by
            rw [← Matrix.transpose_mul, map_coe_mul_inv, Matrix.transpose_one]
          have hR : a.val * (a⁻¹ : SL R m).val = 1 := SL_mul_inv_val a
          calc ((a⁻¹ : SL R m).val.map θ)ᵀ * J_mat R m * (a⁻¹ : SL R m).val
              = ((a⁻¹ : SL R m).val.map θ)ᵀ *
                  ((a.val.map θ)ᵀ * J_mat R m * a.val) * (a⁻¹ : SL R m).val := by rw [ha]
            _ = (((a⁻¹ : SL R m).val.map θ)ᵀ * (a.val.map θ)ᵀ) *
                  J_mat R m * (a.val * (a⁻¹ : SL R m).val) := by
                simp only [Matrix.mul_assoc]
            _ = J_mat R m := by rw [hL, hR, one_mul, mul_one] }
    have hle : FullFixedSL R m θ ≤ H := (Subgroup.closure_le H).mpr (fun _ hx => hx)
    exact hle hg
  · intro h
    exact Subgroup.subset_closure h

lemma mem_Sp_sc_iff {R : Type*} [CommRing R] {ℓ : ℕ} (g : SL R (2 * ℓ)) :
    g ∈ Sp_sc R ℓ ↔ g.valᵀ * J_std R ℓ * g.val = J_std R ℓ := by
  constructor
  · intro hg
    let H : Subgroup (SL R (2 * ℓ)) :=
      { carrier := {x | x.valᵀ * J_std R ℓ * x.val = J_std R ℓ}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb
          change (a * b).valᵀ * J_std R ℓ * (a * b).val = J_std R ℓ
          simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]
          calc b.valᵀ * a.valᵀ * J_std R ℓ * (a.val * b.val)
              = b.valᵀ * (a.valᵀ * J_std R ℓ * a.val) * b.val := by
                simp only [Matrix.mul_assoc]
            _ = b.valᵀ * J_std R ℓ * b.val := by rw [ha]
            _ = J_std R ℓ := hb
        inv_mem' := by
          intro a ha
          change (a⁻¹ : SL R (2 * ℓ)).valᵀ * J_std R ℓ * (a⁻¹ : SL R (2 * ℓ)).val = J_std R ℓ
          have hR : a.val * (a⁻¹ : SL R (2 * ℓ)).val = 1 := SL_mul_inv_val a
          have hL : (a⁻¹ : SL R (2 * ℓ)).valᵀ * a.valᵀ = 1 := by
            rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
          calc (a⁻¹ : SL R (2 * ℓ)).valᵀ * J_std R ℓ * (a⁻¹ : SL R (2 * ℓ)).val
              = (a⁻¹ : SL R (2 * ℓ)).valᵀ * (a.valᵀ * J_std R ℓ * a.val) *
                  (a⁻¹ : SL R (2 * ℓ)).val := by rw [ha]
            _ = ((a⁻¹ : SL R (2 * ℓ)).valᵀ * a.valᵀ) * J_std R ℓ *
                  (a.val * (a⁻¹ : SL R (2 * ℓ)).val) := by simp only [Matrix.mul_assoc]
            _ = J_std R ℓ := by rw [hL, hR, one_mul, mul_one] }
    have hle : Sp_sc R ℓ ≤ H := (Subgroup.closure_le H).mpr (fun _ hx => hx)
    exact hle hg
  · intro h
    exact Subgroup.subset_closure h

lemma mem_FullFixedQuot_iff {R : Type*} [CommRing R] {m d : ℕ} {θ : R ≃+* R} (hd : 0 < d)
    (q : G_A R m d) :
    q ∈ FullFixedQuot R m θ d ↔
      ∃ g : SL R m, QuotientGroup.mk g = q ∧
        ∃ u : R, u ^ d = 1 ∧ (g.val.map θ)ᵀ * J_mat R m * g.val = u • J_mat R m := by
  constructor
  · intro hq
    let H : Subgroup (G_A R m d) :=
      { carrier := {x | ∃ g : SL R m, QuotientGroup.mk g = x ∧
          ∃ u : R, u ^ d = 1 ∧ (g.val.map θ)ᵀ * J_mat R m * g.val = u • J_mat R m}
        one_mem' := ⟨1, rfl, 1, one_pow d, by simp⟩
        mul_mem' := by
          rintro x y ⟨a, rfl, u, hu, ha⟩ ⟨b, rfl, v, hv, hb⟩
          refine ⟨a * b, rfl, u * v, by rw [mul_pow, hu, hv, mul_one], ?_⟩
          rw [map_coe_mul, Matrix.transpose_mul, Matrix.SpecialLinearGroup.coe_mul]
          calc (b.val.map θ)ᵀ * (a.val.map θ)ᵀ * J_mat R m * (a.val * b.val)
              = (b.val.map θ)ᵀ * ((a.val.map θ)ᵀ * J_mat R m * a.val) * b.val := by
                simp only [Matrix.mul_assoc]
            _ = (b.val.map θ)ᵀ * (u • J_mat R m) * b.val := by rw [ha]
            _ = u • ((b.val.map θ)ᵀ * J_mat R m * b.val) := by
                simp only [Matrix.mul_smul, Matrix.smul_mul]
            _ = (u * v) • J_mat R m := by rw [hb, smul_smul]
        inv_mem' := by
          rintro x ⟨a, rfl, u, hu, ha⟩
          obtain ⟨hpow, hmul, hmul'⟩ := inv_pow_eq_one hd hu
          refine ⟨a⁻¹, rfl, u ^ (d - 1), hpow, ?_⟩
          have hL : ((a⁻¹ : SL R m).val.map θ)ᵀ * (a.val.map θ)ᵀ = 1 := by
            rw [← Matrix.transpose_mul, map_coe_mul_inv, Matrix.transpose_one]
          have hR : a.val * (a⁻¹ : SL R m).val = 1 := SL_mul_inv_val a
          have h1 : u ^ (d - 1) • ((a.val.map θ)ᵀ * J_mat R m * a.val) = J_mat R m := by
            rw [ha, smul_smul, hmul', one_smul]
          calc ((a⁻¹ : SL R m).val.map θ)ᵀ * J_mat R m * (a⁻¹ : SL R m).val
              = ((a⁻¹ : SL R m).val.map θ)ᵀ *
                  (u ^ (d - 1) • ((a.val.map θ)ᵀ * J_mat R m * a.val)) *
                  (a⁻¹ : SL R m).val := by rw [h1]
            _ = u ^ (d - 1) • ((((a⁻¹ : SL R m).val.map θ)ᵀ * (a.val.map θ)ᵀ) *
                  J_mat R m * (a.val * (a⁻¹ : SL R m).val)) := by
                simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
            _ = u ^ (d - 1) • J_mat R m := by rw [hL, hR, one_mul, mul_one] }
    have hle : FullFixedQuot R m θ d ≤ H := (Subgroup.closure_le H).mpr (fun _ hx => hx)
    exact hle hq
  · intro h
    exact Subgroup.subset_closure h

-- -----------------------------------------------------------------------------
-- Section 2: Explicit change-of-basis P_mat: FullFixedSL R (2ℓ) .refl ≃* Sp_sc R ℓ
-- -----------------------------------------------------------------------------

def P_mat (R : Type*) [CommRing R] (ℓ : ℕ) : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) R :=
  Matrix.of fun i j =>
    if j.val < ℓ then (if i.val = j.val then 1 else 0)
    else (if i.val + (j.val - ℓ) + 1 = 2 * ℓ then (-1 : R) ^ (j.val - ℓ) else 0)

lemma P_mat_apply (R : Type*) [CommRing R] (ℓ : ℕ) (i j : Fin (2 * ℓ)) :
    P_mat R ℓ i j =
      if j.val < ℓ then (if i.val = j.val then 1 else 0)
      else (if i.val + (j.val - ℓ) + 1 = 2 * ℓ then (-1 : R) ^ (j.val - ℓ) else 0) := rfl

lemma P_mat_transpose_mul (R : Type*) [CommRing R] (ℓ : ℕ) :
    (P_mat R ℓ)ᵀ * P_mat R ℓ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, P_mat_apply, Matrix.one_apply]
  by_cases hi : i.val < ℓ
  · rw [Finset.sum_eq_single i]
    · by_cases hj : j.val < ℓ
      · by_cases hij : i = j
        · subst hij; simp [hi]
        · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          simp [hi, hj, hij, hne]
      · have hne : i.val + (j.val - ℓ) + 1 ≠ 2 * ℓ := by omega
        have hij : i ≠ j := by intro h; subst h; exact hj hi
        simp [hi, hj, hne, hij]
    · intro k _ hki
      have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
      simp [hi, hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  · let r : Fin (2 * ℓ) := ⟨2 * ℓ - 1 - (i.val - ℓ), by omega⟩
    rw [Finset.sum_eq_single r]
    · have hr : r.val + (i.val - ℓ) + 1 = 2 * ℓ := by dsimp [r]; omega
      by_cases hj : j.val < ℓ
      · have hne : r.val ≠ j.val := by dsimp [r]; omega
        have hij : i ≠ j := by intro h; subst h; exact hi hj
        simp [hi, hj, hr, hne, hij]
      · by_cases hij : i = j
        · subst hij
          simp only [hi, hr, ↓reduceIte, ← mul_pow, neg_one_mul, neg_neg, one_pow]
        · have hne : r.val + (j.val - ℓ) + 1 ≠ 2 * ℓ := by
            dsimp [r]; intro h; apply hij; ext; omega
          simp [hi, hj, hr, hne, hij]
    · intro k _ hkr
      have hne : k.val + (i.val - ℓ) + 1 ≠ 2 * ℓ := by
        intro h; apply hkr; ext; dsimp [r]; omega
      simp [hi, hne]
    · intro h; exact absurd (Finset.mem_univ r) h

lemma P_mat_mul_transpose (R : Type*) [CommRing R] (ℓ : ℕ) :
    P_mat R ℓ * (P_mat R ℓ)ᵀ = 1 :=
  mul_eq_one_comm.mp (P_mat_transpose_mul R ℓ)

lemma P_mat_conj_J_mat (R : Type*) [CommRing R] (ℓ : ℕ) :
    (P_mat R ℓ)ᵀ * J_mat R (2 * ℓ) * P_mat R ℓ = J_std R ℓ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, P_mat_apply, J_mat_apply, J_std_apply]
  by_cases hi : i.val < ℓ
  · -- First sum over b (column of J_mat, row of P_mat): only row a = i survives in P_matᵀ
    have hfirst : ∀ b : Fin (2 * ℓ),
        (∑ a : Fin (2 * ℓ), (if i.val < ℓ then if a.val = i.val then (1 : R) else 0
          else if a.val + (i.val - ℓ) + 1 = 2 * ℓ then (-1 : R) ^ (i.val - ℓ) else 0) *
          (if a.val + b.val + 1 = 2 * ℓ then (-1 : R) ^ a.val else 0)) =
        if i.val + b.val + 1 = 2 * ℓ then (-1 : R) ^ i.val else 0 := by
      intro b
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro a _ hai; have : a.val ≠ i.val := fun h => hai (Fin.ext h); simp [hi, this]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hfirst]
    let b₀ : Fin (2 * ℓ) := ⟨2 * ℓ - 1 - i.val, by omega⟩
    rw [Finset.sum_eq_single b₀]
    · have hb₀ : i.val + b₀.val + 1 = 2 * ℓ := by dsimp [b₀]; omega
      by_cases hj : j.val < ℓ
      · have h1 : b₀.val ≠ j.val := by dsimp [b₀]; omega
        have h2 : i.val + ℓ ≠ j.val := by omega
        have h3 : j.val + ℓ ≠ i.val := by omega
        simp [hb₀, hj, h1, h2, h3]
      · by_cases hij : i.val + ℓ = j.val
        · have h1 : b₀.val + (j.val - ℓ) + 1 = 2 * ℓ := by dsimp [b₀]; omega
          have h2 : j.val - ℓ = i.val := by omega
          rw [if_pos hb₀, if_neg hj, if_pos h1, h2, if_pos hij, ← mul_pow, neg_one_mul, neg_neg,
            one_pow]
        · have h1 : b₀.val + (j.val - ℓ) + 1 ≠ 2 * ℓ := by dsimp [b₀]; omega
          have h2 : j.val + ℓ ≠ i.val := by omega
          simp [hb₀, hj, h1, hij, h2]
    · intro b _ hbb₀
      have : i.val + b.val + 1 ≠ 2 * ℓ := by intro h; apply hbb₀; ext; dsimp [b₀]; omega
      simp [this]
    · intro h; exact absurd (Finset.mem_univ b₀) h
  · let a₀ : Fin (2 * ℓ) := ⟨2 * ℓ - 1 - (i.val - ℓ), by omega⟩
    have hfirst : ∀ b : Fin (2 * ℓ),
        (∑ a : Fin (2 * ℓ), (if i.val < ℓ then if a.val = i.val then (1 : R) else 0
          else if a.val + (i.val - ℓ) + 1 = 2 * ℓ then (-1 : R) ^ (i.val - ℓ) else 0) *
          (if a.val + b.val + 1 = 2 * ℓ then (-1 : R) ^ a.val else 0)) =
        if b.val = i.val - ℓ then -1 else 0 := by
      intro b
      rw [Finset.sum_eq_single a₀]
      · have ha₀ : a₀.val + (i.val - ℓ) + 1 = 2 * ℓ := by dsimp [a₀]; omega
        by_cases hb : b.val = i.val - ℓ
        · have h2 : a₀.val + b.val + 1 = 2 * ℓ := by omega
          rw [if_neg hi, if_pos ha₀, if_pos h2, if_pos hb, ← pow_add]
          have hodd : i.val - ℓ + a₀.val = 2 * ℓ - 1 := by dsimp [a₀]; omega
          rw [hodd]
          have hℓ : 1 ≤ ℓ := by omega
          have : 2 * ℓ - 1 = 2 * (ℓ - 1) + 1 := by omega
          rw [this, pow_succ, pow_mul]
          norm_num
        · have h2 : a₀.val + b.val + 1 ≠ 2 * ℓ := by dsimp [a₀]; omega
          simp [hi, ha₀, h2, hb]
      · intro a _ haa₀
        have : a.val + (i.val - ℓ) + 1 ≠ 2 * ℓ := by intro h; apply haa₀; ext; dsimp [a₀]; omega
        simp [hi, this]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    simp_rw [hfirst]
    let b₀ : Fin (2 * ℓ) := ⟨i.val - ℓ, by omega⟩
    rw [Finset.sum_eq_single b₀]
    · have hb₀ : b₀.val = i.val - ℓ := rfl
      by_cases hj : j.val < ℓ
      · have h1 : i.val + ℓ ≠ j.val := by omega
        by_cases hji : j.val + ℓ = i.val
        · have h2 : b₀.val = j.val := by dsimp [b₀]; omega
          rw [if_pos hb₀, if_pos hj, if_pos h2, if_neg h1, if_pos hji, mul_one]
        · have h2 : b₀.val ≠ j.val := by dsimp [b₀]; omega
          rw [if_pos hb₀, if_pos hj, if_neg h2, if_neg h1, if_neg hji, mul_zero]
      · have h1 : b₀.val + (j.val - ℓ) + 1 ≠ 2 * ℓ := by dsimp [b₀]; omega
        have h2 : i.val + ℓ ≠ j.val := by omega
        have h3 : j.val + ℓ ≠ i.val := by omega
        rw [if_pos hb₀, if_neg hj, if_neg h1, if_neg h2, if_neg h3, mul_zero]
    · intro b _ hbb₀
      have : b.val ≠ i.val - ℓ := fun h => hbb₀ (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ b₀) h

def conjP (R : Type*) [CommRing R] (ℓ : ℕ) : SL R (2 * ℓ) ≃* SL R (2 * ℓ) where
  toFun g := ⟨(P_mat R ℓ)ᵀ * g.val * P_mat R ℓ, by
    rw [Matrix.det_mul, Matrix.det_mul, g.prop, mul_one, mul_comm,
      ← Matrix.det_mul, P_mat_mul_transpose, Matrix.det_one]⟩
  invFun g := ⟨P_mat R ℓ * g.val * (P_mat R ℓ)ᵀ, by
    rw [Matrix.det_mul, Matrix.det_mul, g.prop, mul_one, mul_comm,
      ← Matrix.det_mul, P_mat_transpose_mul, Matrix.det_one]⟩
  left_inv g := by
    apply Subtype.ext
    change P_mat R ℓ * ((P_mat R ℓ)ᵀ * g.val * P_mat R ℓ) * (P_mat R ℓ)ᵀ = g.val
    calc P_mat R ℓ * ((P_mat R ℓ)ᵀ * g.val * P_mat R ℓ) * (P_mat R ℓ)ᵀ
        = (P_mat R ℓ * (P_mat R ℓ)ᵀ) * g.val * (P_mat R ℓ * (P_mat R ℓ)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = g.val := by rw [P_mat_mul_transpose, one_mul, mul_one]
  right_inv g := by
    apply Subtype.ext
    change (P_mat R ℓ)ᵀ * (P_mat R ℓ * g.val * (P_mat R ℓ)ᵀ) * P_mat R ℓ = g.val
    calc (P_mat R ℓ)ᵀ * (P_mat R ℓ * g.val * (P_mat R ℓ)ᵀ) * P_mat R ℓ
        = ((P_mat R ℓ)ᵀ * P_mat R ℓ) * g.val * ((P_mat R ℓ)ᵀ * P_mat R ℓ) := by
          simp only [Matrix.mul_assoc]
      _ = g.val := by rw [P_mat_transpose_mul, one_mul, mul_one]
  map_mul' a b := by
    apply Subtype.ext
    change (P_mat R ℓ)ᵀ * (a.val * b.val) * P_mat R ℓ =
      ((P_mat R ℓ)ᵀ * a.val * P_mat R ℓ) * ((P_mat R ℓ)ᵀ * b.val * P_mat R ℓ)
    calc (P_mat R ℓ)ᵀ * (a.val * b.val) * P_mat R ℓ
        = (P_mat R ℓ)ᵀ * a.val * (P_mat R ℓ * (P_mat R ℓ)ᵀ) * b.val * P_mat R ℓ := by
          rw [P_mat_mul_transpose, mul_one]
          simp only [Matrix.mul_assoc]
      _ = ((P_mat R ℓ)ᵀ * a.val * P_mat R ℓ) * ((P_mat R ℓ)ᵀ * b.val * P_mat R ℓ) := by
          simp only [Matrix.mul_assoc]

lemma conjP_mem_Sp_sc_iff (R : Type*) [CommRing R] (ℓ : ℕ) (g : SL R (2 * ℓ)) :
    conjP R ℓ g ∈ Sp_sc R ℓ ↔ g ∈ FullFixedSL R (2 * ℓ) (RingEquiv.refl R) := by
  rw [mem_Sp_sc_iff, mem_FullFixedSL_iff]
  change ((P_mat R ℓ)ᵀ * g.val * P_mat R ℓ)ᵀ * J_std R ℓ *
    ((P_mat R ℓ)ᵀ * g.val * P_mat R ℓ) = J_std R ℓ ↔
    (g.val.map (RingEquiv.refl R))ᵀ * J_mat R (2 * ℓ) * g.val = J_mat R (2 * ℓ)
  have hmap : g.val.map (RingEquiv.refl R) = g.val := by ext i j; rfl
  rw [hmap, ← P_mat_conj_J_mat R ℓ]
  have hlhs :
      ((P_mat R ℓ)ᵀ * g.val * P_mat R ℓ)ᵀ * ((P_mat R ℓ)ᵀ * J_mat R (2 * ℓ) * P_mat R ℓ) *
        ((P_mat R ℓ)ᵀ * g.val * P_mat R ℓ) =
      (P_mat R ℓ)ᵀ * (g.valᵀ * J_mat R (2 * ℓ) * g.val) * P_mat R ℓ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hmul : P_mat R ℓ * ((P_mat R ℓ)ᵀ * (J_mat R (2 * ℓ) * (P_mat R ℓ *
        ((P_mat R ℓ)ᵀ * (g.val * P_mat R ℓ))))) = J_mat R (2 * ℓ) * (g.val * P_mat R ℓ) := by
      rw [← Matrix.mul_assoc (P_mat R ℓ), P_mat_mul_transpose, one_mul,
        ← Matrix.mul_assoc (P_mat R ℓ), P_mat_mul_transpose, one_mul]
    rw [hmul]
  rw [hlhs]
  constructor
  · intro h
    have h2 : P_mat R ℓ * ((P_mat R ℓ)ᵀ * (g.valᵀ * J_mat R (2 * ℓ) * g.val) * P_mat R ℓ) *
        (P_mat R ℓ)ᵀ =
        P_mat R ℓ * ((P_mat R ℓ)ᵀ * J_mat R (2 * ℓ) * P_mat R ℓ) * (P_mat R ℓ)ᵀ := by
      rw [h]
    have hL : P_mat R ℓ * ((P_mat R ℓ)ᵀ * (g.valᵀ * J_mat R (2 * ℓ) * g.val) * P_mat R ℓ) *
        (P_mat R ℓ)ᵀ = g.valᵀ * J_mat R (2 * ℓ) * g.val := by
      calc P_mat R ℓ * ((P_mat R ℓ)ᵀ * (g.valᵀ * J_mat R (2 * ℓ) * g.val) * P_mat R ℓ) *
            (P_mat R ℓ)ᵀ
          = (P_mat R ℓ * (P_mat R ℓ)ᵀ) * (g.valᵀ * J_mat R (2 * ℓ) * g.val) *
            (P_mat R ℓ * (P_mat R ℓ)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = g.valᵀ * J_mat R (2 * ℓ) * g.val := by rw [P_mat_mul_transpose, one_mul, mul_one]
    have hR : P_mat R ℓ * ((P_mat R ℓ)ᵀ * J_mat R (2 * ℓ) * P_mat R ℓ) * (P_mat R ℓ)ᵀ =
        J_mat R (2 * ℓ) := by
      calc P_mat R ℓ * ((P_mat R ℓ)ᵀ * J_mat R (2 * ℓ) * P_mat R ℓ) * (P_mat R ℓ)ᵀ
          = (P_mat R ℓ * (P_mat R ℓ)ᵀ) * J_mat R (2 * ℓ) * (P_mat R ℓ * (P_mat R ℓ)ᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = J_mat R (2 * ℓ) := by rw [P_mat_mul_transpose, one_mul, mul_one]
    rwa [hL, hR] at h2
  · intro h; rw [h]

lemma conjP_mem_Z_d_iff (R : Type*) [CommRing R] (ℓ d : ℕ) (hd : 0 < d) (g : SL R (2 * ℓ)) :
    conjP R ℓ g ∈ Z_d R (2 * ℓ) d ↔ g ∈ Z_d R (2 * ℓ) d := by
  rw [mem_Z_d_iff hd, mem_Z_d_iff hd]
  constructor
  · rintro ⟨u, hu, hg⟩
    refine ⟨u, hu, ?_⟩
    have h1 : (P_mat R ℓ)ᵀ * g.val * P_mat R ℓ = u • 1 := hg
    calc g.val = (P_mat R ℓ * (P_mat R ℓ)ᵀ) * g.val * (P_mat R ℓ * (P_mat R ℓ)ᵀ) := by
          rw [P_mat_mul_transpose, one_mul, mul_one]
      _ = P_mat R ℓ * ((P_mat R ℓ)ᵀ * g.val * P_mat R ℓ) * (P_mat R ℓ)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = P_mat R ℓ * (u • 1) * (P_mat R ℓ)ᵀ := by rw [h1]
      _ = u • (P_mat R ℓ * (P_mat R ℓ)ᵀ) := by simp
      _ = u • 1 := by rw [P_mat_mul_transpose]
  · rintro ⟨u, hu, hg⟩
    refine ⟨u, hu, ?_⟩
    change (P_mat R ℓ)ᵀ * g.val * P_mat R ℓ = u • 1
    rw [hg, Matrix.mul_smul, Matrix.smul_mul, mul_one, P_mat_transpose_mul]

def fullFixedSLEquivSp (R : Type*) [CommRing R] (ℓ : ℕ) :
    FullFixedSL R (2 * ℓ) (RingEquiv.refl R) ≃* Sp_sc R ℓ where
  toFun g := ⟨conjP R ℓ g.val, (conjP_mem_Sp_sc_iff R ℓ g.val).mpr g.prop⟩
  invFun h := ⟨(conjP R ℓ).symm h.val,
    (conjP_mem_Sp_sc_iff R ℓ _).mp (by simp [h.prop])⟩
  left_inv g := by ext1; exact (conjP R ℓ).symm_apply_apply g.val
  right_inv h := by ext1; exact (conjP R ℓ).apply_symm_apply h.val
  map_mul' a b := by ext1; exact (conjP R ℓ).map_mul a.val b.val

lemma subgroupOf_Z_d_Sp_sc_odd {R : Type*} [CommRing R] {ℓ d : ℕ} (hℓ : 0 < ℓ)
    (hd : 0 < d) (hodd : Odd d) :
    (Z_d R (2 * ℓ) d).subgroupOf (Sp_sc R ℓ) = ⊥ := by
  ext ⟨g, hg⟩
  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_bot, Subtype.ext_iff]
  rw [mem_Z_d_iff hd]
  constructor
  · rintro ⟨u, hu, hgu⟩
    have hsp : g.valᵀ * J_std R ℓ * g.val = J_std R ℓ := (mem_Sp_sc_iff g).mp hg
    rw [hgu] at hsp
    have hu2 : u ^ 2 = 1 := by
      have : (u * u) • J_std R ℓ = (1 : R) • J_std R ℓ := by
        simpa [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          one_mul, mul_one] using hsp
      rw [sq]; exact smul_J_std_inj hℓ this
    obtain ⟨k, rfl⟩ := hodd
    have hu1 : u = 1 := by
      have hpow : u ^ (2 * k + 1) = (u ^ 2) ^ k * u := by rw [pow_succ, pow_mul]
      rw [hu2, one_pow, one_mul] at hpow
      exact hpow.symm.trans hu
    ext1; rw [hgu, hu1, one_smul]; rfl
  · intro h; subst h; exact ⟨1, one_pow d, by simp⟩

lemma subgroupOf_Z_d_Sp_sc_even {R : Type*} [CommRing R] {ℓ d : ℕ} (hℓ : 0 < ℓ)
    (hd : 0 < d) (heven : Even d) :
    (Z_d R (2 * ℓ) d).subgroupOf (Sp_sc R ℓ) = (Z_d R (2 * ℓ) 2).subgroupOf (Sp_sc R ℓ) := by
  ext ⟨g, hg⟩
  simp only [Subgroup.mem_subgroupOf]
  rw [mem_Z_d_iff hd, mem_Z_d_iff (by omega : 0 < 2)]
  constructor
  · rintro ⟨u, _, hgu⟩
    have hsp : g.valᵀ * J_std R ℓ * g.val = J_std R ℓ := (mem_Sp_sc_iff g).mp hg
    rw [hgu] at hsp
    have hu2 : u ^ 2 = 1 := by
      have : (u * u) • J_std R ℓ = (1 : R) • J_std R ℓ := by
        simpa [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          one_mul, mul_one] using hsp
      rw [sq]; exact smul_J_std_inj hℓ this
    exact ⟨u, hu2, hgu⟩
  · rintro ⟨u, hu2, hgu⟩
    obtain ⟨k, rfl⟩ := heven
    refine ⟨u, ?_, hgu⟩
    rw [← two_mul, pow_mul, hu2, one_pow]

/-- General quotient-of-map isomorphism: `H.map (mk' N) ≃* H ⧸ N.subgroupOf H`. -/
noncomputable def mapMkEquivQuot {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (H : Subgroup G) : H.map (QuotientGroup.mk' N) ≃* H ⧸ N.subgroupOf H := by
  let f : H →* G ⧸ N := (QuotientGroup.mk' N).comp H.subtype
  have hker : f.ker = N.subgroupOf H := by
    ext x
    simp [f, MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hrange : f.range = H.map (QuotientGroup.mk' N) := by
    ext y
    simp [f, MonoidHom.mem_range, Subgroup.mem_map]
  exact (MulEquiv.subgroupCongr hrange.symm).trans
    ((QuotientGroup.quotientKerEquivRange f).symm.trans (QuotientGroup.quotientMulEquivOfEq hker))

/-- Ring-level collapse for `ImTwistedQuot` with `θ = id` (Part 3(3)). -/
noncomputable def imTwistedQuotEquivSpSc (R : Type*) [CommRing R] {ℓ d : ℕ}
    (hℓ : 0 < ℓ) (hd : 0 < d) (hodd : Odd d) :
    ImTwistedQuot R (2 * ℓ) (RingEquiv.refl R) d ≃* Sp_sc R ℓ := by
  let e1 := mapMkEquivQuot (Z_d R (2 * ℓ) d) (FullFixedSL R (2 * ℓ) (RingEquiv.refl R))
  have hsub : (Z_d R (2 * ℓ) d).subgroupOf (FullFixedSL R (2 * ℓ) (RingEquiv.refl R)) = ⊥ := by
    ext g
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_bot]
    have h1 : g.val ∈ Z_d R (2 * ℓ) d ↔
        (fullFixedSLEquivSp R ℓ g).val ∈ Z_d R (2 * ℓ) d :=
      (conjP_mem_Z_d_iff R ℓ d hd g.val).symm
    rw [h1]
    have h2 : fullFixedSLEquivSp R ℓ g ∈ (Z_d R (2 * ℓ) d).subgroupOf (Sp_sc R ℓ) ↔
        fullFixedSLEquivSp R ℓ g = 1 := by
      rw [subgroupOf_Z_d_Sp_sc_odd hℓ hd hodd, Subgroup.mem_bot]
    change fullFixedSLEquivSp R ℓ g ∈ (Z_d R (2 * ℓ) d).subgroupOf (Sp_sc R ℓ) ↔ g = 1
    rw [h2]
    exact (fullFixedSLEquivSp R ℓ).map_eq_one_iff
  exact e1.trans ((QuotientGroup.quotientMulEquivOfEq hsub).trans
    ((QuotientGroup.quotientBot).trans (fullFixedSLEquivSp R ℓ)))

noncomputable def imTwistedQuotEquivSpAd (R : Type*) [CommRing R] {ℓ d : ℕ}
    (hℓ : 0 < ℓ) (hd : 0 < d) (heven : Even d) :
    ImTwistedQuot R (2 * ℓ) (RingEquiv.refl R) d ≃* Sp_ad R ℓ := by
  let e1 := mapMkEquivQuot (Z_d R (2 * ℓ) d) (FullFixedSL R (2 * ℓ) (RingEquiv.refl R))
  let φ := fullFixedSLEquivSp R ℓ
  have hmap : ((Z_d R (2 * ℓ) d).subgroupOf (FullFixedSL R (2 * ℓ) (RingEquiv.refl R))).map
      φ.toMonoidHom = (Z_d R (2 * ℓ) 2).subgroupOf (Sp_sc R ℓ) := by
    rw [← subgroupOf_Z_d_Sp_sc_even hℓ hd heven]
    ext y
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (conjP_mem_Z_d_iff R ℓ d hd x.val).mpr hx
    · intro hy
      refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      have h3 : conjP R ℓ (φ.symm y).val = y.val :=
        congrArg Subtype.val (φ.apply_symm_apply y)
      exact (conjP_mem_Z_d_iff R ℓ d hd (φ.symm y).val).mp (h3.symm ▸ hy)
  exact e1.trans (QuotientGroup.congr _ _ φ hmap)

-- -----------------------------------------------------------------------------
-- Section 3: TwistedRootGen ⊆ FullFixedSL, det = 1, and Sp_{2ℓ}(k) generation
-- -----------------------------------------------------------------------------

lemma elemMat_apply {R : Type*} [CommRing R] {m : ℕ} (i j a b : Fin m) :
    elemMat R i j a b = if i = a ∧ j = b then 1 else 0 :=
  Matrix.single_apply i j (1 : R) a b

lemma elemMat_transpose {R : Type*} [CommRing R] {m : ℕ} (i j : Fin m) :
    (elemMat R i j)ᵀ = elemMat R j i := by
  ext a b; simp [elemMat_apply, Matrix.transpose_apply, and_comm]

lemma elemMat_map {R : Type*} [CommRing R] {m : ℕ} (θ : R ≃+* R) (i j : Fin m) :
    (elemMat R i j).map θ = elemMat R i j := by
  ext a b
  simp only [Matrix.map_apply, elemMat_apply]
  split_ifs <;> simp

lemma elemMat_mul_elemMat {R : Type*} [CommRing R] {m : ℕ} (i j k l : Fin m) :
    elemMat R i j * elemMat R k l = if j = k then elemMat R i l else 0 := by
  ext a b
  simp only [Matrix.mul_apply, elemMat_apply]
  rw [Finset.sum_eq_single j]
  · by_cases hjk : j = k
    · subst hjk; by_cases hia : i = a <;> by_cases hlb : l = b <;> simp [hia, hlb, elemMat_apply]
    · simp [hjk, Ne.symm hjk]
  · intro c _ hcj; simp [hcj.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma elemMat_mul_elemMat_of_eq {R : Type*} [CommRing R] {m : ℕ} (i j l : Fin m) :
    elemMat R i j * elemMat R j l = elemMat R i l := by
  rw [elemMat_mul_elemMat, if_pos rfl]

lemma elemMat_mul_elemMat_of_ne {R : Type*} [CommRing R] {m : ℕ} {i j k l : Fin m}
    (h : j ≠ k) : elemMat R i j * elemMat R k l = 0 := by
  rw [elemMat_mul_elemMat, if_neg h]

lemma elemMat_mul_J_mat {R : Type*} [CommRing R] {m : ℕ} {i j j' : Fin m}
    (h : j.val + j'.val + 1 = m) :
    elemMat R i j * J_mat R m = (-1 : R) ^ j.val • elemMat R i j' := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, elemMat_apply, J_mat_apply]
  rw [Finset.sum_eq_single j]
  · by_cases hia : i = a
    · by_cases hjb : j' = b
      · subst hjb; simp [hia, h]
      · have hne : j.val + b.val + 1 ≠ m := by intro hb; apply hjb; ext; omega
        simp [hia, hjb, hne]
    · simp [hia]
  · intro c _ hcj; simp [hcj.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma J_mat_mul_elemMat {R : Type*} [CommRing R] {m : ℕ} {i i' j : Fin m}
    (h : i'.val + i.val + 1 = m) :
    J_mat R m * elemMat R i j = (-1 : R) ^ i'.val • elemMat R i' j := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, elemMat_apply, J_mat_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hjb : j = b
    · by_cases hia : i' = a
      · subst hia; simp [hjb, h]
      · have hne : a.val + i.val + 1 ≠ m := by intro ha; apply hia; ext; omega
        simp [hjb, hia, hne]
    · simp [hjb]
  · intro c _ hci; simp [hci.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma neg_one_pow_add_odd {R : Type*} [CommRing R] {a b : ℕ} (h : Odd (a + b)) :
    (-1 : R) ^ a + (-1 : R) ^ b = 0 := by
  obtain ⟨k, hk⟩ := h
  have hmul : (-1 : R) ^ a * (-1 : R) ^ b = -1 := by
    rw [← pow_add, hk, pow_succ, pow_mul]; norm_num
  have hinv : (-1 : R) ^ a * (-1 : R) ^ a = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hb : (-1 : R) ^ b = -(-1 : R) ^ a := by
    calc (-1 : R) ^ b = 1 * (-1 : R) ^ b := (one_mul _).symm
      _ = ((-1 : R) ^ a * (-1 : R) ^ a) * (-1 : R) ^ b := by rw [hinv]
      _ = (-1 : R) ^ a * ((-1 : R) ^ a * (-1 : R) ^ b) := by rw [mul_assoc]
      _ = (-1 : R) ^ a * (-1) := by rw [hmul]
      _ = -(-1 : R) ^ a := by ring
  rw [hb, add_neg_cancel]

lemma neg_one_pow_eq_of_even_sum {R : Type*} [CommRing R] {a b : ℕ} (h : Even (a + b)) :
    (-1 : R) ^ a = (-1 : R) ^ b := by
  obtain ⟨k, hk⟩ := h
  have hmul : (-1 : R) ^ a * (-1 : R) ^ b = 1 := by
    rw [← pow_add, hk, ← two_mul, pow_mul]; norm_num
  have hinv : (-1 : R) ^ a * (-1 : R) ^ a = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc (-1 : R) ^ a = (-1 : R) ^ a * 1 := (mul_one _).symm
    _ = (-1 : R) ^ a * ((-1 : R) ^ a * (-1 : R) ^ b) := by rw [hmul]
    _ = ((-1 : R) ^ a * (-1 : R) ^ a) * (-1 : R) ^ b := by rw [← mul_assoc]
    _ = (-1 : R) ^ b := by rw [hinv, one_mul]

lemma det_one_add_smul_elemMat {R : Type*} [CommRing R] {m : ℕ} {i j : Fin m}
    (hij : i ≠ j) (t : R) :
    (1 + t • elemMat R i j).det = 1 := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · simp only [Equiv.Perm.sign_one, Equiv.Perm.coe_one, id_eq, one_smul]
    apply Finset.prod_eq_one
    intro x _
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, elemMat_apply]
    have : ¬(i = x ∧ j = x) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
    simp [this]
  · intro σ _ hσ
    suffices h0 : ∏ x : Fin m, (1 + t • elemMat R i j) (σ x) x = 0 by rw [h0, smul_zero]
    have hex : ∃ x : Fin m, σ x ≠ x := by
      by_contra h
      push Not at h
      exact hσ (Equiv.ext h)
    obtain ⟨x, hx⟩ := hex
    by_cases hxj : x = j ∧ σ x = i
    · apply Finset.prod_eq_zero (Finset.mem_univ i)
      have hσi : σ i ≠ i := by
        intro heq
        have : i = x := σ.injective (heq.trans hxj.2.symm)
        exact hij (this.trans hxj.1)
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, elemMat_apply,
        if_neg hσi, zero_add]
      have : ¬(i = σ i ∧ j = i) := fun h => hij h.2.symm
      simp [this]
    · apply Finset.prod_eq_zero (Finset.mem_univ x)
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, elemMat_apply,
        if_neg hx, zero_add]
      have : ¬(i = σ x ∧ j = x) := fun ⟨h1, h2⟩ => hxj ⟨h2.symm, h1.symm⟩
      simp [this]
  · intro h; exact absurd (Finset.mem_univ 1) h

lemma mat_map_add {R : Type*} [CommRing R] {m : ℕ} (θ : R ≃+* R)
    (A B : Matrix (Fin m) (Fin m) R) : (A + B).map θ = A.map θ + B.map θ := by
  ext a b; simp [Matrix.map_apply]

lemma mat_map_one {R : Type*} [CommRing R] {m : ℕ} (θ : R ≃+* R) :
    (1 : Matrix (Fin m) (Fin m) R).map θ = 1 := by
  ext a b; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp

lemma mat_map_smul {R : Type*} [CommRing R] {m : ℕ} (θ : R ≃+* R) (t : R)
    (A : Matrix (Fin m) (Fin m) R) : (t • A).map θ = θ t • A.map θ := by
  ext a b; simp [Matrix.map_apply]

lemma twistedRootGen_subset_fullFixedSL {R : Type*} [CommRing R] {m : ℕ} {θ : R ≃+* R}
    (hθ : ∀ x, θ (θ x) = x) :
    TwistedRootGen R m θ ⊆ FullFixedSL R m θ := by
  intro g hg
  change g ∈ FullFixedSL R m θ
  rw [mem_FullFixedSL_iff]
  rcases hg with
    ⟨i, j, t, hij, hijm, hsign, hgv⟩ |
    ⟨i, j, i', j', t, hij, hijm, hi2, hj2, hi'j, hj'i, hgv⟩ |
    ⟨i, k, i', a, b, hk2, hik, hii', hrel, hgv⟩
  · -- Type I: 1 + t E_{ij}
    have hmap : (g.val.map θ)ᵀ = 1 + θ t • elemMat R j i := by
      rw [hgv, mat_map_add, mat_map_one, mat_map_smul, elemMat_map,
        Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, elemMat_transpose]
    rw [hmap, hgv]
    have h1 : elemMat R j i * J_mat R m = (-1 : R) ^ i.val • elemMat R j j :=
      elemMat_mul_J_mat hijm
    have h2 : J_mat R m * elemMat R i j = (-1 : R) ^ j.val • elemMat R j j :=
      J_mat_mul_elemMat (by omega)
    have h3 : elemMat R j j * elemMat R i j = 0 := elemMat_mul_elemMat_of_ne hij.symm
    have hcoeff : θ t * (-1 : R) ^ i.val + t * (-1 : R) ^ j.val = 0 := by
      have hodd : Odd (i.val + (m + j.val)) := ⟨j.val + i.val, by omega⟩
      have hsum : (-1 : R) ^ i.val + (-1 : R) ^ (m + j.val) = 0 := neg_one_pow_add_odd hodd
      rw [pow_add] at hsum
      calc θ t * (-1 : R) ^ i.val + t * (-1 : R) ^ j.val
          = θ t * (-1 : R) ^ i.val + ((-1 : R) ^ m * θ t) * (-1 : R) ^ j.val := by rw [hsign]
        _ = θ t * ((-1 : R) ^ i.val + (-1 : R) ^ m * (-1 : R) ^ j.val) := by ring
        _ = θ t * 0 := by rw [hsum]
        _ = 0 := mul_zero _
    calc (1 + θ t • elemMat R j i) * J_mat R m * (1 + t • elemMat R i j)
        = (J_mat R m + (θ t * (-1 : R) ^ i.val) • elemMat R j j) * (1 + t • elemMat R i j) := by
          rw [add_mul, one_mul, Matrix.smul_mul, h1, smul_smul]
      _ = J_mat R m + (θ t * (-1 : R) ^ i.val + t * (-1 : R) ^ j.val) • elemMat R j j := by
          simp only [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, h2, h3,
            smul_zero, add_zero, smul_smul, add_smul]
          abel
      _ = J_mat R m := by rw [hcoeff, zero_smul, add_zero]
  · -- Type IIa: 1 + t E_{ij} + s E_{i'j'}
    set s : R := (-1 : R) ^ (i.val + j.val + 1) * θ t
    have hθs : θ s = (-1 : R) ^ (i.val + j.val + 1) * t := by
      simp [s, map_mul, map_pow, hθ]
    have hmap : (g.val.map θ)ᵀ = 1 + θ t • elemMat R j i + θ s • elemMat R j' i' := by
      rw [hgv, mat_map_add, mat_map_add, mat_map_one, mat_map_smul, mat_map_smul,
        elemMat_map, elemMat_map, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one,
        Matrix.transpose_smul, Matrix.transpose_smul, elemMat_transpose, elemMat_transpose]
    rw [hmap, hgv]
    have hL1 : elemMat R j i * J_mat R m = (-1 : R) ^ i.val • elemMat R j j' :=
      elemMat_mul_J_mat (by omega)
    have hL2 : elemMat R j' i' * J_mat R m = (-1 : R) ^ i'.val • elemMat R j' j :=
      elemMat_mul_J_mat hi'j
    have hR1 : J_mat R m * elemMat R i j = (-1 : R) ^ j'.val • elemMat R j' j :=
      J_mat_mul_elemMat hj'i
    have hR2 : J_mat R m * elemMat R i' j' = (-1 : R) ^ j.val • elemMat R j j' :=
      J_mat_mul_elemMat (by omega)
    have hne1 : j' ≠ i := by intro h; subst h; omega
    have hne2 : j' ≠ i' := by intro h; apply hij; ext; have := congrArg Fin.val h; omega
    have hne3 : j ≠ i := hij.symm
    have hne4 : j ≠ i' := by intro h; subst h; omega
    have hQ1 : elemMat R j j' * elemMat R i j = 0 := elemMat_mul_elemMat_of_ne hne1
    have hQ2 : elemMat R j j' * elemMat R i' j' = 0 := elemMat_mul_elemMat_of_ne hne2
    have hQ3 : elemMat R j' j * elemMat R i j = 0 := elemMat_mul_elemMat_of_ne hne3
    have hQ4 : elemMat R j' j * elemMat R i' j' = 0 := elemMat_mul_elemMat_of_ne hne4
    have hc1 : θ t * (-1 : R) ^ i.val + s * (-1 : R) ^ j.val = 0 := by
      have hodd : Odd (i.val + (i.val + j.val + 1 + j.val)) := ⟨i.val + j.val, by omega⟩
      have hsum : (-1 : R) ^ i.val + (-1 : R) ^ (i.val + j.val + 1 + j.val) = 0 :=
        neg_one_pow_add_odd hodd
      rw [pow_add] at hsum
      dsimp [s]
      calc θ t * (-1 : R) ^ i.val + (-1 : R) ^ (i.val + j.val + 1) * θ t * (-1 : R) ^ j.val
          = θ t * ((-1 : R) ^ i.val + (-1 : R) ^ (i.val + j.val + 1) * (-1 : R) ^ j.val) := by ring
        _ = θ t * 0 := by rw [hsum]
        _ = 0 := mul_zero _
    have hc2 : θ s * (-1 : R) ^ i'.val + t * (-1 : R) ^ j'.val = 0 := by
      have hodd : Odd ((i.val + j.val + 1 + i'.val) + j'.val) := ⟨m - 1, by omega⟩
      have hsum : (-1 : R) ^ (i.val + j.val + 1 + i'.val) + (-1 : R) ^ j'.val = 0 :=
        neg_one_pow_add_odd hodd
      rw [pow_add] at hsum
      rw [hθs]
      calc (-1 : R) ^ (i.val + j.val + 1) * t * (-1 : R) ^ i'.val + t * (-1 : R) ^ j'.val
          = t * ((-1 : R) ^ (i.val + j.val + 1) * (-1 : R) ^ i'.val + (-1 : R) ^ j'.val) := by ring
        _ = t * 0 := by rw [hsum]
        _ = 0 := mul_zero _
    calc (1 + θ t • elemMat R j i + θ s • elemMat R j' i') * J_mat R m *
            (1 + t • elemMat R i j + s • elemMat R i' j')
        = (J_mat R m + (θ t * (-1 : R) ^ i.val) • elemMat R j j' +
            (θ s * (-1 : R) ^ i'.val) • elemMat R j' j) *
            (1 + t • elemMat R i j + s • elemMat R i' j') := by
          simp only [add_mul, one_mul, Matrix.smul_mul, hL1, hL2, smul_smul]
      _ = J_mat R m + (θ t * (-1 : R) ^ i.val + s * (-1 : R) ^ j.val) • elemMat R j j' +
            (θ s * (-1 : R) ^ i'.val + t * (-1 : R) ^ j'.val) • elemMat R j' j := by
          simp only [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
            hR1, hR2, hQ1, hQ2, hQ3, hQ4, smul_zero, add_zero, smul_smul, add_smul]
          abel
      _ = J_mat R m := by rw [hc1, hc2, zero_smul, zero_smul, add_zero, add_zero]
  · -- Type IIb: 1 + a E_{ik} + c E_{ki'} + b E_{ii'}
    set c : R := (-1 : R) ^ (i.val + k.val + 1) * θ a
    have hθc : θ c = (-1 : R) ^ (i.val + k.val + 1) * a := by
      simp [c, map_mul, map_pow, hθ]
    have hmap : (g.val.map θ)ᵀ =
        1 + θ a • elemMat R k i + θ c • elemMat R i' k + θ b • elemMat R i' i := by
      rw [hgv]
      simp only [mat_map_add, mat_map_one, mat_map_smul, elemMat_map,
        Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, elemMat_transpose]
    rw [hmap, hgv]
    have hL1 : elemMat R k i * J_mat R m = (-1 : R) ^ i.val • elemMat R k i' :=
      elemMat_mul_J_mat hii'
    have hL2 : elemMat R i' k * J_mat R m = (-1 : R) ^ k.val • elemMat R i' k :=
      elemMat_mul_J_mat (by omega)
    have hL3 : elemMat R i' i * J_mat R m = (-1 : R) ^ i.val • elemMat R i' i' :=
      elemMat_mul_J_mat hii'
    have hR1 : J_mat R m * elemMat R i k = (-1 : R) ^ i'.val • elemMat R i' k :=
      J_mat_mul_elemMat (by omega)
    have hR2 : J_mat R m * elemMat R k i' = (-1 : R) ^ k.val • elemMat R k i' :=
      J_mat_mul_elemMat (by omega)
    have hR3 : J_mat R m * elemMat R i i' = (-1 : R) ^ i'.val • elemMat R i' i' :=
      J_mat_mul_elemMat (by omega)
    have hki' : k ≠ i' := by intro h; apply hik; ext; have := congrArg Fin.val h; omega
    have hii'_ne : i ≠ i' := by intro h; apply hik; ext; have := congrArg Fin.val h; omega
    have hQ1 : elemMat R k i' * elemMat R i k = 0 := elemMat_mul_elemMat_of_ne hii'_ne.symm
    have hQ2 : elemMat R k i' * elemMat R k i' = 0 := elemMat_mul_elemMat_of_ne hki'.symm
    have hQ3 : elemMat R k i' * elemMat R i i' = 0 := elemMat_mul_elemMat_of_ne hii'_ne.symm
    have hQ4 : elemMat R i' k * elemMat R i k = 0 := elemMat_mul_elemMat_of_ne hik.symm
    have hQ5 : elemMat R i' k * elemMat R k i' = elemMat R i' i' := elemMat_mul_elemMat_of_eq _ _ _
    have hQ6 : elemMat R i' k * elemMat R i i' = 0 := elemMat_mul_elemMat_of_ne hik.symm
    have hQ7 : elemMat R i' i' * elemMat R i k = 0 := elemMat_mul_elemMat_of_ne hii'_ne.symm
    have hQ8 : elemMat R i' i' * elemMat R k i' = 0 := elemMat_mul_elemMat_of_ne hki'.symm
    have hQ9 : elemMat R i' i' * elemMat R i i' = 0 := elemMat_mul_elemMat_of_ne hii'_ne.symm
    have hi_eq_i' : (-1 : R) ^ i'.val = (-1 : R) ^ i.val :=
      neg_one_pow_eq_of_even_sum ⟨k.val, by omega⟩
    have hc1 : θ a * (-1 : R) ^ i.val + c * (-1 : R) ^ k.val = 0 := by
      have hodd : Odd (i.val + (i.val + k.val + 1 + k.val)) := ⟨i.val + k.val, by omega⟩
      have hsum : (-1 : R) ^ i.val + (-1 : R) ^ (i.val + k.val + 1 + k.val) = 0 :=
        neg_one_pow_add_odd hodd
      rw [pow_add] at hsum
      dsimp [c]
      calc θ a * (-1 : R) ^ i.val + (-1 : R) ^ (i.val + k.val + 1) * θ a * (-1 : R) ^ k.val
          = θ a * ((-1 : R) ^ i.val + (-1 : R) ^ (i.val + k.val + 1) * (-1 : R) ^ k.val) := by ring
        _ = θ a * 0 := by rw [hsum]
        _ = 0 := mul_zero _
    have hc2 : θ c * (-1 : R) ^ k.val + a * (-1 : R) ^ i'.val = 0 := by
      rw [hi_eq_i', hθc]
      have hodd : Odd ((i.val + k.val + 1 + k.val) + i.val) := ⟨i.val + k.val, by omega⟩
      have hsum : (-1 : R) ^ (i.val + k.val + 1 + k.val) + (-1 : R) ^ i.val = 0 :=
        neg_one_pow_add_odd hodd
      rw [pow_add] at hsum
      calc (-1 : R) ^ (i.val + k.val + 1) * a * (-1 : R) ^ k.val + a * (-1 : R) ^ i.val
          = a * ((-1 : R) ^ (i.val + k.val + 1) * (-1 : R) ^ k.val + (-1 : R) ^ i.val) := by ring
        _ = a * 0 := by rw [hsum]
        _ = 0 := mul_zero _
    have hc3 : θ b * (-1 : R) ^ i.val + b * (-1 : R) ^ i'.val +
        θ c * (-1 : R) ^ k.val * c = 0 := by
      rw [hi_eq_i', hθc]
      dsimp [c]
      have hsq : (-1 : R) ^ (i.val + k.val + 1) * (-1 : R) ^ (i.val + k.val + 1) = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      calc θ b * (-1 : R) ^ i.val + b * (-1 : R) ^ i.val +
            (-1 : R) ^ (i.val + k.val + 1) * a * (-1 : R) ^ k.val *
              ((-1 : R) ^ (i.val + k.val + 1) * θ a)
          = (-1 : R) ^ i.val * (b + θ b) +
            ((-1 : R) ^ (i.val + k.val + 1) * (-1 : R) ^ (i.val + k.val + 1)) *
              (-1 : R) ^ k.val * (a * θ a) := by ring
        _ = (-1 : R) ^ i.val * (b + θ b) + (-1 : R) ^ k.val * (a * θ a) := by rw [hsq, one_mul]
        _ = 0 := hrel
    calc (1 + θ a • elemMat R k i + θ c • elemMat R i' k + θ b • elemMat R i' i) * J_mat R m *
            (1 + a • elemMat R i k + c • elemMat R k i' + b • elemMat R i i')
        = (J_mat R m + (θ a * (-1 : R) ^ i.val) • elemMat R k i' +
            (θ c * (-1 : R) ^ k.val) • elemMat R i' k +
            (θ b * (-1 : R) ^ i.val) • elemMat R i' i') *
            (1 + a • elemMat R i k + c • elemMat R k i' + b • elemMat R i i') := by
          simp only [add_mul, one_mul, Matrix.smul_mul, hL1, hL2, hL3, smul_smul]
      _ = J_mat R m + (θ a * (-1 : R) ^ i.val + c * (-1 : R) ^ k.val) • elemMat R k i' +
            (θ c * (-1 : R) ^ k.val + a * (-1 : R) ^ i'.val) • elemMat R i' k +
            (θ b * (-1 : R) ^ i.val + b * (-1 : R) ^ i'.val +
              θ c * (-1 : R) ^ k.val * c) • elemMat R i' i' := by
          simp only [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
            hR1, hR2, hR3, hQ1, hQ2, hQ3, hQ4, hQ5, hQ6, hQ7, hQ8, hQ9,
            smul_zero, add_zero, smul_smul, add_smul]
          have hcm : c * (θ c * (-1 : R) ^ k.val) = θ c * (-1 : R) ^ k.val * c := mul_comm _ _
          rw [hcm]; abel
      _ = J_mat R m := by
          rw [hc1, hc2, hc3, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero]

lemma elemTwistedSL_le_fullFixedSL {R : Type*} [CommRing R] {m : ℕ} {θ : R ≃+* R}
    (hθ : ∀ x, θ (θ x) = x) :
    ElemTwistedSL R m θ ≤ FullFixedSL R m θ :=
  (Subgroup.closure_le (FullFixedSL R m θ)).mpr (twistedRootGen_subset_fullFixedSL hθ)

lemma elemTwistedQuot_le_imTwistedQuot {R : Type*} [CommRing R] {m d : ℕ} {θ : R ≃+* R}
    (hθ : ∀ x, θ (θ x) = x) :
    ElemTwistedQuot R m θ d ≤ ImTwistedQuot R m θ d :=
  Subgroup.map_mono (elemTwistedSL_le_fullFixedSL hθ)

lemma imTwistedQuot_le_fullFixedQuot (R : Type*) [CommRing R] (m : ℕ) (θ : R ≃+* R) (d : ℕ) :
    ImTwistedQuot R m θ d ≤ FullFixedQuot R m θ d := by
  rintro q ⟨g, hg, rfl⟩
  apply Subgroup.subset_closure
  refine ⟨g, rfl, 1, one_pow d, ?_⟩
  rw [one_smul]
  exact (mem_FullFixedSL_iff g).mp hg

-- Index helpers on Fin (2 * ℓ)
def lo {ℓ : ℕ} (r : Fin ℓ) : Fin (2 * ℓ) := ⟨r.val, by omega⟩
def hi {ℓ : ℕ} (r : Fin ℓ) : Fin (2 * ℓ) := ⟨r.val + ℓ, by omega⟩
def rev {ℓ : ℕ} (r : Fin ℓ) : Fin (2 * ℓ) := ⟨2 * ℓ - 1 - r.val, by omega⟩

lemma lo_ne_hi {ℓ : ℕ} (a b : Fin ℓ) : lo a ≠ hi b := by
  intro h; have := congrArg Fin.val h; dsimp [lo, hi] at this; omega

lemma hi_ne_lo {ℓ : ℕ} (a b : Fin ℓ) : hi a ≠ lo b := (lo_ne_hi b a).symm

lemma lo_inj {ℓ : ℕ} {a b : Fin ℓ} (h : lo a = lo b) : a = b := by
  ext; have := congrArg Fin.val h; dsimp [lo] at this; exact this

lemma hi_inj {ℓ : ℕ} {a b : Fin ℓ} (h : hi a = hi b) : a = b := by
  ext; have := congrArg Fin.val h; dsimp [hi] at this; omega

lemma lo_ne_rev {ℓ : ℕ} (a b : Fin ℓ) : lo a ≠ rev b := by
  intro h; have := congrArg Fin.val h; dsimp [lo, rev] at this; omega

lemma lo_eq_lo_iff {ℓ : ℕ} (a b : Fin ℓ) : lo a = lo b ↔ a = b :=
  ⟨lo_inj, fun h => h ▸ rfl⟩

lemma hi_eq_hi_iff {ℓ : ℕ} (a b : Fin ℓ) : hi a = hi b ↔ a = b :=
  ⟨hi_inj, fun h => h ▸ rfl⟩

lemma P_mat_apply_lo {R : Type*} [CommRing R] {ℓ : ℕ} (a : Fin ℓ) (i : Fin (2 * ℓ)) :
    P_mat R ℓ (lo a) i = if lo a = i then 1 else 0 := by
  have ha := a.isLt
  have hi_lt := i.isLt
  rw [P_mat_apply]
  by_cases hi1 : i.val < ℓ
  · by_cases h : lo a = i
    · have hv : (lo a).val = i.val := congrArg Fin.val h
      rw [if_pos hi1, if_pos hv, if_pos h]
    · have hv : (lo a).val ≠ i.val := fun heq => h (Fin.ext heq)
      rw [if_pos hi1, if_neg hv, if_neg h]
  · have hne : (lo a).val + (i.val - ℓ) + 1 ≠ 2 * ℓ := by dsimp [lo]; omega
    have h : lo a ≠ i := fun heq => by have := congrArg Fin.val heq; dsimp [lo] at this; omega
    rw [if_neg hi1, if_neg hne, if_neg h]

lemma P_mat_apply_rev {R : Type*} [CommRing R] {ℓ : ℕ} (a : Fin ℓ) (i : Fin (2 * ℓ)) :
    P_mat R ℓ (rev a) i = if hi a = i then (-1 : R) ^ a.val else 0 := by
  have ha := a.isLt
  have hi_lt := i.isLt
  rw [P_mat_apply]
  by_cases hi1 : i.val < ℓ
  · have hne : (rev a).val ≠ i.val := by dsimp [rev]; omega
    have h : hi a ≠ i := fun heq => by have := congrArg Fin.val heq; dsimp [hi] at this; omega
    rw [if_pos hi1, if_neg hne, if_neg h]
  · by_cases h : hi a = i
    · have hv : a.val + ℓ = i.val := congrArg Fin.val h
      have h1 : (rev a).val + (i.val - ℓ) + 1 = 2 * ℓ := by dsimp [rev]; omega
      have h2 : i.val - ℓ = a.val := by omega
      rw [if_neg hi1, if_pos h1, h2, if_pos h]
    · have hv : a.val + ℓ ≠ i.val := fun heq => h (Fin.ext heq)
      have h1 : (rev a).val + (i.val - ℓ) + 1 ≠ 2 * ℓ := by dsimp [rev]; omega
      rw [if_neg hi1, if_neg h1, if_neg h]

lemma P_mat_conj_elemMat_gen {R : Type*} [CommRing R] {ℓ : ℕ}
    (u v u' v' : Fin (2 * ℓ)) (su sv : R)
    (hu : ∀ i, P_mat R ℓ u i = if u' = i then su else 0)
    (hv : ∀ j, P_mat R ℓ v j = if v' = j then sv else 0) :
    (P_mat R ℓ)ᵀ * elemMat R u v * P_mat R ℓ = (su * sv) • elemMat R u' v' := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    elemMat_apply]
  have h1 : ∀ c : Fin (2 * ℓ),
      (∑ d : Fin (2 * ℓ), P_mat R ℓ d i * (if u = d ∧ v = c then (1 : R) else 0)) =
      if v = c then P_mat R ℓ u i else 0 := by
    intro c
    rw [Finset.sum_eq_single u]
    · by_cases hvc : v = c <;> simp [hvc]
    · intro d _ hdu; simp [hdu.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  rw [Finset.sum_eq_single v]
  · simp only [↓reduceIte, hu, hv]
    split_ifs <;> simp_all
  · intro c _ hcv; simp [hcv.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma P_mat_conj_elemMat_lo_lo {R : Type*} [CommRing R] {ℓ : ℕ} (a b : Fin ℓ) :
    (P_mat R ℓ)ᵀ * elemMat R (lo a) (lo b) * P_mat R ℓ = elemMat R (lo a) (lo b) := by
  simpa using P_mat_conj_elemMat_gen (lo a) (lo b) (lo a) (lo b) (1 : R) (1 : R)
    (P_mat_apply_lo a) (P_mat_apply_lo b)

lemma P_mat_conj_elemMat_lo_rev {R : Type*} [CommRing R] {ℓ : ℕ} (a b : Fin ℓ) :
    (P_mat R ℓ)ᵀ * elemMat R (lo a) (rev b) * P_mat R ℓ =
      (-1 : R) ^ b.val • elemMat R (lo a) (hi b) := by
  simpa using P_mat_conj_elemMat_gen (lo a) (rev b) (lo a) (hi b) 1 ((-1 : R) ^ b.val)
    (P_mat_apply_lo a) (P_mat_apply_rev b)

lemma P_mat_conj_elemMat_rev_lo {R : Type*} [CommRing R] {ℓ : ℕ} (a b : Fin ℓ) :
    (P_mat R ℓ)ᵀ * elemMat R (rev a) (lo b) * P_mat R ℓ =
      (-1 : R) ^ a.val • elemMat R (hi a) (lo b) := by
  simpa using P_mat_conj_elemMat_gen (rev a) (lo b) (hi a) (lo b) ((-1 : R) ^ a.val) 1
    (P_mat_apply_rev a) (P_mat_apply_lo b)

lemma P_mat_conj_elemMat_rev_rev {R : Type*} [CommRing R] {ℓ : ℕ} (a b : Fin ℓ) :
    (P_mat R ℓ)ᵀ * elemMat R (rev a) (rev b) * P_mat R ℓ =
      (-1 : R) ^ (a.val + b.val) • elemMat R (hi a) (hi b) := by
  rw [pow_add]
  exact P_mat_conj_elemMat_gen (rev a) (rev b) (hi a) (hi b) ((-1 : R) ^ a.val) ((-1 : R) ^ b.val)
    (P_mat_apply_rev a) (P_mat_apply_rev b)

-- Image of ElemTwistedSL in Sp_sc via conjP
def Ep_std (R : Type*) [CommRing R] (ℓ : ℕ) : Subgroup (SL R (2 * ℓ)) :=
  (ElemTwistedSL R (2 * ℓ) (RingEquiv.refl R)).map (conjP R ℓ).toMonoidHom

lemma Ep_std_le_Sp_sc (R : Type*) [CommRing R] (ℓ : ℕ) : Ep_std R ℓ ≤ Sp_sc R ℓ := by
  rintro x ⟨g, hg, rfl⟩
  exact (conjP_mem_Sp_sc_iff R ℓ g).mpr (elemTwistedSL_le_fullFixedSL (fun _ => rfl) hg)

-- The 5 standard symplectic root generator families in SL R (2 * ℓ), proved in Ep_std R ℓ
def T_U {R : Type*} [CommRing R] {ℓ : ℕ} (a : Fin ℓ) (t : R) : SL R (2 * ℓ) :=
  ⟨1 + t • elemMat R (lo a) (hi a), det_one_add_smul_elemMat (lo_ne_hi a a) t⟩

def T_L {R : Type*} [CommRing R] {ℓ : ℕ} (a : Fin ℓ) (t : R) : SL R (2 * ℓ) :=
  ⟨1 + t • elemMat R (hi a) (lo a), det_one_add_smul_elemMat (hi_ne_lo a a) t⟩

def T_D {R : Type*} [CommRing R] {ℓ : ℕ} {a b : Fin ℓ} (hab : a ≠ b) (t : R) : SL R (2 * ℓ) :=
  ⟨1 + t • elemMat R (lo a) (lo b) + (-t) • elemMat R (hi b) (hi a), by
    have hmul : (1 + t • elemMat R (lo a) (lo b)) * (1 + (-t) • elemMat R (hi b) (hi a)) =
        1 + t • elemMat R (lo a) (lo b) + (-t) • elemMat R (hi b) (hi a) := by
      simp only [mul_add, add_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
        elemMat_mul_elemMat_of_ne (lo_ne_hi b b), smul_zero, add_zero, add_assoc]
    rw [← hmul, Matrix.det_mul, det_one_add_smul_elemMat (fun h => hab (lo_inj h)),
      det_one_add_smul_elemMat (fun h => hab.symm (hi_inj h)), one_mul]⟩

def T_S {R : Type*} [CommRing R] {ℓ : ℕ} {a b : Fin ℓ} (_hab : a ≠ b) (t : R) : SL R (2 * ℓ) :=
  ⟨1 + t • elemMat R (lo a) (hi b) + t • elemMat R (lo b) (hi a), by
    have hmul : (1 + t • elemMat R (lo a) (hi b)) * (1 + t • elemMat R (lo b) (hi a)) =
        1 + t • elemMat R (lo a) (hi b) + t • elemMat R (lo b) (hi a) := by
      simp only [mul_add, add_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
        elemMat_mul_elemMat_of_ne (hi_ne_lo b b), smul_zero, add_zero, add_assoc]
    rw [← hmul, Matrix.det_mul, det_one_add_smul_elemMat (lo_ne_hi a b),
      det_one_add_smul_elemMat (lo_ne_hi b a), one_mul]⟩

def T_B {R : Type*} [CommRing R] {ℓ : ℕ} {a b : Fin ℓ} (_hab : a ≠ b) (t : R) : SL R (2 * ℓ) :=
  ⟨1 + t • elemMat R (hi a) (lo b) + t • elemMat R (hi b) (lo a), by
    have hmul : (1 + t • elemMat R (hi a) (lo b)) * (1 + t • elemMat R (hi b) (lo a)) =
        1 + t • elemMat R (hi a) (lo b) + t • elemMat R (hi b) (lo a) := by
      simp only [mul_add, add_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
        elemMat_mul_elemMat_of_ne (lo_ne_hi b b), smul_zero, add_zero, add_assoc]
    rw [← hmul, Matrix.det_mul, det_one_add_smul_elemMat (hi_ne_lo a b),
      det_one_add_smul_elemMat (hi_ne_lo b a), one_mul]⟩

lemma T_U_mem_Ep_std {R : Type*} [CommRing R] {ℓ : ℕ} (a : Fin ℓ) (t : R) :
    T_U a t ∈ Ep_std R ℓ := by
  let s : R := (-1 : R) ^ a.val * t
  let g : SL R (2 * ℓ) := ⟨1 + s • elemMat R (lo a) (rev a),
    det_one_add_smul_elemMat (lo_ne_rev a a) s⟩
  refine ⟨g, Subgroup.subset_closure ?_, ?_⟩
  · left
    refine ⟨lo a, rev a, s, lo_ne_rev a a, by dsimp [lo, rev]; omega, ?_, rfl⟩
    rw [pow_mul]; norm_num
  · apply Subtype.ext
    change (P_mat R ℓ)ᵀ * (1 + s • elemMat R (lo a) (rev a)) * P_mat R ℓ =
      1 + t • elemMat R (lo a) (hi a)
    simp only [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
      P_mat_transpose_mul, P_mat_conj_elemMat_lo_rev, smul_smul, s]
    have hsq : (-1 : R) ^ a.val * t * (-1 : R) ^ a.val = t := by
      calc (-1 : R) ^ a.val * t * (-1 : R) ^ a.val
          = ((-1 : R) ^ a.val * (-1 : R) ^ a.val) * t := by ring
        _ = t := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [hsq]

lemma T_L_mem_Ep_std {R : Type*} [CommRing R] {ℓ : ℕ} (a : Fin ℓ) (t : R) :
    T_L a t ∈ Ep_std R ℓ := by
  let s : R := (-1 : R) ^ a.val * t
  let g : SL R (2 * ℓ) := ⟨1 + s • elemMat R (rev a) (lo a),
    det_one_add_smul_elemMat (lo_ne_rev a a).symm s⟩
  refine ⟨g, Subgroup.subset_closure ?_, ?_⟩
  · left
    refine ⟨rev a, lo a, s, (lo_ne_rev a a).symm, by dsimp [lo, rev]; omega, ?_, rfl⟩
    rw [pow_mul]; norm_num
  · apply Subtype.ext
    change (P_mat R ℓ)ᵀ * (1 + s • elemMat R (rev a) (lo a)) * P_mat R ℓ =
      1 + t • elemMat R (hi a) (lo a)
    simp only [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
      P_mat_transpose_mul, P_mat_conj_elemMat_rev_lo, smul_smul, s]
    have hsq : (-1 : R) ^ a.val * t * (-1 : R) ^ a.val = t := by
      calc (-1 : R) ^ a.val * t * (-1 : R) ^ a.val
          = ((-1 : R) ^ a.val * (-1 : R) ^ a.val) * t := by ring
        _ = t := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [hsq]

lemma T_D_mem_Ep_std {R : Type*} [CommRing R] {ℓ : ℕ} {a b : Fin ℓ} (hab : a ≠ b) (t : R) :
    T_D hab t ∈ Ep_std R ℓ := by
  let s : R := (-1 : R) ^ (a.val + b.val + 1) * t
  let g : SL R (2 * ℓ) :=
    ⟨1 + t • elemMat R (lo a) (lo b) + s • elemMat R (rev b) (rev a), by
      have hmul : (1 + t • elemMat R (lo a) (lo b)) * (1 + s • elemMat R (rev b) (rev a)) =
          1 + t • elemMat R (lo a) (lo b) + s • elemMat R (rev b) (rev a) := by
        simp only [mul_add, add_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
          elemMat_mul_elemMat_of_ne (lo_ne_rev b b), smul_zero, add_zero, add_assoc]
      have hrev : rev b ≠ rev a := by
        intro h; apply hab; ext; have := congrArg Fin.val h; dsimp [rev] at this; omega
      rw [← hmul, Matrix.det_mul, det_one_add_smul_elemMat (fun h => hab (lo_inj h)),
        det_one_add_smul_elemMat hrev, one_mul]⟩
  refine ⟨g, Subgroup.subset_closure ?_, ?_⟩
  · right; left
    refine ⟨lo a, lo b, rev b, rev a, t, fun h => hab (lo_inj h), by dsimp [lo]; omega,
      by dsimp [lo]; omega, by dsimp [lo]; omega, by dsimp [lo, rev]; omega,
      by dsimp [lo, rev]; omega, rfl⟩
  · apply Subtype.ext
    change (P_mat R ℓ)ᵀ * (1 + t • elemMat R (lo a) (lo b) + s • elemMat R (rev b) (rev a)) *
        P_mat R ℓ =
      1 + t • elemMat R (lo a) (lo b) + (-t) • elemMat R (hi b) (hi a)
    simp only [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
      P_mat_transpose_mul, P_mat_conj_elemMat_lo_lo, P_mat_conj_elemMat_rev_rev, smul_smul, s]
    have hcoeff : (-1 : R) ^ (a.val + b.val + 1) * t * (-1 : R) ^ (b.val + a.val) = -t := by
      have hpow : (-1 : R) ^ (a.val + b.val + 1) * (-1 : R) ^ (b.val + a.val) = -1 := by
        rw [← pow_add]
        have : a.val + b.val + 1 + (b.val + a.val) = 2 * (a.val + b.val) + 1 := by omega
        rw [this, pow_succ, pow_mul]; norm_num
      calc (-1 : R) ^ (a.val + b.val + 1) * t * (-1 : R) ^ (b.val + a.val)
          = ((-1 : R) ^ (a.val + b.val + 1) * (-1 : R) ^ (b.val + a.val)) * t := by ring
        _ = -t := by rw [hpow]; ring
    rw [hcoeff]

lemma T_S_mem_Ep_std {R : Type*} [CommRing R] {ℓ : ℕ} {a b : Fin ℓ} (hab : a ≠ b) (t : R) :
    T_S hab t ∈ Ep_std R ℓ := by
  let s1 : R := (-1 : R) ^ b.val * t
  let s2 : R := (-1 : R) ^ ((lo a).val + (rev b).val + 1) * s1
  let g : SL R (2 * ℓ) :=
    ⟨1 + s1 • elemMat R (lo a) (rev b) + s2 • elemMat R (lo b) (rev a), by
      have hmul : (1 + s1 • elemMat R (lo a) (rev b)) * (1 + s2 • elemMat R (lo b) (rev a)) =
          1 + s1 • elemMat R (lo a) (rev b) + s2 • elemMat R (lo b) (rev a) := by
        simp only [mul_add, add_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
          elemMat_mul_elemMat_of_ne (lo_ne_rev b b).symm, smul_zero, add_zero, add_assoc]
      rw [← hmul, Matrix.det_mul, det_one_add_smul_elemMat (lo_ne_rev a b),
        det_one_add_smul_elemMat (lo_ne_rev b a), one_mul]⟩
  refine ⟨g, Subgroup.subset_closure ?_, ?_⟩
  · right; left
    refine ⟨lo a, rev b, lo b, rev a, s1, lo_ne_rev a b,
      by dsimp [lo, rev]; intro h; apply hab; ext; omega,
      by dsimp [lo]; omega, by dsimp [rev]; omega,
      by dsimp [lo, rev]; omega, by dsimp [lo, rev]; omega, rfl⟩
  · apply Subtype.ext
    change (P_mat R ℓ)ᵀ * (1 + s1 • elemMat R (lo a) (rev b) + s2 • elemMat R (lo b) (rev a)) *
        P_mat R ℓ =
      1 + t • elemMat R (lo a) (hi b) + t • elemMat R (lo b) (hi a)
    simp only [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
      P_mat_transpose_mul, P_mat_conj_elemMat_lo_rev, smul_smul, s2, s1]
    have hc1 : (-1 : R) ^ b.val * t * (-1 : R) ^ b.val = t := by
      calc (-1 : R) ^ b.val * t * (-1 : R) ^ b.val
          = ((-1 : R) ^ b.val * (-1 : R) ^ b.val) * t := by ring
        _ = t := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    have hc2 : (-1 : R) ^ ((lo a).val + (rev b).val + 1) * ((-1 : R) ^ b.val * t) *
        (-1 : R) ^ a.val = t := by
      have hpow : (-1 : R) ^ ((lo a).val + (rev b).val + 1) * (-1 : R) ^ b.val *
          (-1 : R) ^ a.val = 1 := by
        rw [← pow_add, ← pow_add]
        have hev : (lo a).val + (rev b).val + 1 + b.val + a.val = 2 * (ℓ + a.val) := by
          dsimp [lo, rev]; omega
        rw [hev, pow_mul]; norm_num
      calc (-1 : R) ^ ((lo a).val + (rev b).val + 1) * ((-1 : R) ^ b.val * t) * (-1 : R) ^ a.val
          = ((-1 : R) ^ ((lo a).val + (rev b).val + 1) * (-1 : R) ^ b.val *
              (-1 : R) ^ a.val) * t := by ring
        _ = t := by rw [hpow, one_mul]
    rw [hc1, hc2]

lemma T_B_mem_Ep_std {R : Type*} [CommRing R] {ℓ : ℕ} {a b : Fin ℓ} (hab : a ≠ b) (t : R) :
    T_B hab t ∈ Ep_std R ℓ := by
  let s1 : R := (-1 : R) ^ a.val * t
  let s2 : R := (-1 : R) ^ ((rev a).val + (lo b).val + 1) * s1
  let g : SL R (2 * ℓ) :=
    ⟨1 + s1 • elemMat R (rev a) (lo b) + s2 • elemMat R (rev b) (lo a), by
      have hmul : (1 + s1 • elemMat R (rev a) (lo b)) * (1 + s2 • elemMat R (rev b) (lo a)) =
          1 + s1 • elemMat R (rev a) (lo b) + s2 • elemMat R (rev b) (lo a) := by
        simp only [mul_add, add_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
          elemMat_mul_elemMat_of_ne (lo_ne_rev b b), smul_zero, add_zero, add_assoc]
      rw [← hmul, Matrix.det_mul, det_one_add_smul_elemMat (lo_ne_rev b a).symm,
        det_one_add_smul_elemMat (lo_ne_rev a b).symm, one_mul]⟩
  refine ⟨g, Subgroup.subset_closure ?_, ?_⟩
  · right; left
    refine ⟨rev a, lo b, rev b, lo a, s1, (lo_ne_rev b a).symm,
      by dsimp [lo, rev]; intro h; apply hab; ext; omega,
      by dsimp [rev]; omega, by dsimp [lo]; omega,
      by dsimp [lo, rev]; omega, by dsimp [lo, rev]; omega, rfl⟩
  · apply Subtype.ext
    change (P_mat R ℓ)ᵀ * (1 + s1 • elemMat R (rev a) (lo b) + s2 • elemMat R (rev b) (lo a)) *
        P_mat R ℓ =
      1 + t • elemMat R (hi a) (lo b) + t • elemMat R (hi b) (lo a)
    simp only [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
      P_mat_transpose_mul, P_mat_conj_elemMat_rev_lo, smul_smul, s2, s1]
    have hc1 : (-1 : R) ^ a.val * t * (-1 : R) ^ a.val = t := by
      calc (-1 : R) ^ a.val * t * (-1 : R) ^ a.val
          = ((-1 : R) ^ a.val * (-1 : R) ^ a.val) * t := by ring
        _ = t := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    have hc2 : (-1 : R) ^ ((rev a).val + (lo b).val + 1) * ((-1 : R) ^ a.val * t) *
        (-1 : R) ^ b.val = t := by
      have hpow : (-1 : R) ^ ((rev a).val + (lo b).val + 1) * (-1 : R) ^ a.val *
          (-1 : R) ^ b.val = 1 := by
        rw [← pow_add, ← pow_add]
        have hev : (rev a).val + (lo b).val + 1 + a.val + b.val = 2 * (ℓ + b.val) := by
          dsimp [lo, rev]; omega
        rw [hev, pow_mul]; norm_num
      calc (-1 : R) ^ ((rev a).val + (lo b).val + 1) * ((-1 : R) ^ a.val * t) * (-1 : R) ^ b.val
          = ((-1 : R) ^ ((rev a).val + (lo b).val + 1) * (-1 : R) ^ a.val *
              (-1 : R) ^ b.val) * t := by ring
        _ = t := by rw [hpow, one_mul]
    rw [hc1, hc2]

-- Derived Weyl flip S_op and diagonal scaling D_op in Ep_std k ℓ
def S_op {k : Type*} [Field k] {ℓ : ℕ} (a : Fin ℓ) (u : k) : SL k (2 * ℓ) :=
  T_U a u * T_L a (-u⁻¹) * T_U a u

def D_op {k : Type*} [Field k] {ℓ : ℕ} (a : Fin ℓ) (u : k) : SL k (2 * ℓ) :=
  S_op a u * S_op a (-1)

lemma S_op_mem_Ep_std {k : Type*} [Field k] {ℓ : ℕ} (a : Fin ℓ) (u : k) :
    S_op a u ∈ Ep_std k ℓ :=
  mul_mem (mul_mem (T_U_mem_Ep_std a u) (T_L_mem_Ep_std a (-u⁻¹))) (T_U_mem_Ep_std a u)

lemma D_op_mem_Ep_std {k : Type*} [Field k] {ℓ : ℕ} (a : Fin ℓ) (u : k) :
    D_op a u ∈ Ep_std k ℓ :=
  mul_mem (S_op_mem_Ep_std a u) (S_op_mem_Ep_std a (-1))

lemma S_op_val {k : Type*} [Field k] {ℓ : ℕ} (a : Fin ℓ) {u : k} (hu : u ≠ 0) :
    (S_op a u).val = 1 - elemMat k (lo a) (lo a) - elemMat k (hi a) (hi a) +
      u • elemMat k (lo a) (hi a) + (-u⁻¹) • elemMat k (hi a) (lo a) := by
  change (1 + u • elemMat k (lo a) (hi a)) * (1 + (-u⁻¹) • elemMat k (hi a) (lo a)) *
      (1 + u • elemMat k (lo a) (hi a)) = _
  simp only [mul_add, add_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
    elemMat_mul_elemMat_of_eq, elemMat_mul_elemMat_of_ne (hi_ne_lo a a),
    smul_zero, add_zero, smul_smul]
  have h1 : u * -u⁻¹ = -1 := by field_simp [hu]
  have h2 : -u⁻¹ * u = -1 := by field_simp [hu]
  rw [h1, h2]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma D_op_val {k : Type*} [Field k] {ℓ : ℕ} (a : Fin ℓ) {u : k} (hu : u ≠ 0) :
    (D_op a u).val = 1 + (u - 1) • elemMat k (lo a) (lo a) +
      (u⁻¹ - 1) • elemMat k (hi a) (hi a) := by
  change (S_op a u).val * (S_op a (-1)).val = _
  rw [S_op_val a hu, S_op_val a (by norm_num : (-1 : k) ≠ 0)]
  have hinv : -(-1 : k)⁻¹ = 1 := by norm_num
  rw [hinv]
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, Matrix.mul_smul,
    Matrix.smul_mul, elemMat_mul_elemMat_of_eq, elemMat_mul_elemMat_of_ne (lo_ne_hi a a),
    elemMat_mul_elemMat_of_ne (hi_ne_lo a a), smul_zero, sub_zero, add_zero, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma elemMat_mul_apply {R : Type*} [CommRing R] {m : ℕ} (p q i j : Fin m)
    (M : Matrix (Fin m) (Fin m) R) :
    (elemMat R p q * M) i j = if p = i then M q j else 0 := by
  simp only [Matrix.mul_apply, elemMat_apply]
  rw [Finset.sum_eq_single q]
  · by_cases h : p = i <;> simp [h]
  · intro x _ hxq; simp [hxq.symm]
  · intro h; exact absurd (Finset.mem_univ q) h

lemma S_op_mul_apply {k : Type*} [Field k] {ℓ : ℕ} (a : Fin ℓ) {u : k} (hu : u ≠ 0)
    (M : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) k) (i j : Fin (2 * ℓ)) :
    ((S_op a u).val * M) i j =
      if i = lo a then u * M (hi a) j
      else if i = hi a then -u⁻¹ * M (lo a) j
      else M i j := by
  rw [S_op_val a hu]
  simp only [add_mul, sub_mul, one_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, elemMat_mul_apply]
  by_cases h1 : i = lo a
  · subst h1; simp [hi_ne_lo]
  · by_cases h2 : i = hi a
    · subst h2; simp [lo_ne_hi, hi_ne_lo]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

lemma D_op_mul_apply {k : Type*} [Field k] {ℓ : ℕ} (a : Fin ℓ) {u : k} (hu : u ≠ 0)
    (M : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) k) (i j : Fin (2 * ℓ)) :
    ((D_op a u).val * M) i j =
      if i = lo a then u * M (lo a) j
      else if i = hi a then u⁻¹ * M (hi a) j
      else M i j := by
  rw [D_op_val a hu]
  simp only [add_mul, one_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, elemMat_mul_apply]
  by_cases h1 : i = lo a
  · subst h1; simp [hi_ne_lo]; ring
  · by_cases h2 : i = hi a
    · subst h2; simp [lo_ne_hi, hi_ne_lo]; ring
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

lemma T_U_mul_apply {R : Type*} [CommRing R] {ℓ : ℕ} (a : Fin ℓ) (t : R)
    (M : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) R) (i j : Fin (2 * ℓ)) :
    ((T_U a t).val * M) i j = M i j + if lo a = i then t * M (hi a) j else 0 := by
  change ((1 + t • elemMat R (lo a) (hi a)) * M) i j = _
  simp [add_mul, elemMat_mul_apply]

lemma T_L_mul_apply {R : Type*} [CommRing R] {ℓ : ℕ} (a : Fin ℓ) (t : R)
    (M : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) R) (i j : Fin (2 * ℓ)) :
    ((T_L a t).val * M) i j = M i j + if hi a = i then t * M (lo a) j else 0 := by
  change ((1 + t • elemMat R (hi a) (lo a)) * M) i j = _
  simp [add_mul, elemMat_mul_apply]

lemma T_D_mul_apply {R : Type*} [CommRing R] {ℓ : ℕ} {a b : Fin ℓ} (hab : a ≠ b) (t : R)
    (M : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) R) (i j : Fin (2 * ℓ)) :
    ((T_D hab t).val * M) i j =
      M i j + (if lo a = i then t * M (lo b) j else 0) +
        (if hi b = i then -(t * M (hi a) j) else 0) := by
  change ((1 + t • elemMat R (lo a) (lo b) + (-t) • elemMat R (hi b) (hi a)) * M) i j = _
  simp only [add_mul, one_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    elemMat_mul_apply]
  split_ifs <;> ring

lemma T_S_mul_apply {R : Type*} [CommRing R] {ℓ : ℕ} {a b : Fin ℓ} (hab : a ≠ b) (t : R)
    (M : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) R) (i j : Fin (2 * ℓ)) :
    ((T_S hab t).val * M) i j =
      M i j + (if lo a = i then t * M (hi b) j else 0) +
        (if lo b = i then t * M (hi a) j else 0) := by
  change ((1 + t • elemMat R (lo a) (hi b) + t • elemMat R (lo b) (hi a)) * M) i j = _
  simp [add_mul, elemMat_mul_apply]

lemma T_B_mul_apply {R : Type*} [CommRing R] {ℓ : ℕ} {a b : Fin ℓ} (hab : a ≠ b) (t : R)
    (M : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) R) (i j : Fin (2 * ℓ)) :
    ((T_B hab t).val * M) i j =
      M i j + (if hi a = i then t * M (lo b) j else 0) +
        (if hi b = i then t * M (lo a) j else 0) := by
  change ((1 + t • elemMat R (hi a) (lo b) + t • elemMat R (hi b) (lo a)) * M) i j = _
  simp [add_mul, elemMat_mul_apply]

-- Invariant for symplectic row reduction over any field k
def FixSet {k : Type*} [Field k] {ℓ : ℕ} (n : ℕ)
    (M : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) k) : Prop :=
  ∀ r : Fin ℓ, r.val < n →
    (∀ i, M i (lo r) = (1 : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) k) i (lo r)) ∧
    (∀ i, M i (hi r) = (1 : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) k) i (hi r))

lemma J_std_mul_lo {R : Type*} [CommRing R] {ℓ : ℕ} (M : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) R)
    (r : Fin ℓ) (c : Fin (2 * ℓ)) :
    (J_std R ℓ * M) (lo r) c = M (hi r) c := by
  simp only [Matrix.mul_apply, J_std_apply, lo, hi]
  rw [Finset.sum_eq_single (hi r)]
  · simp [hi]
  · intro x _ hx
    have h1 : r.val + ℓ ≠ x.val := fun heq => hx (Fin.ext heq.symm)
    have h2 : x.val + ℓ ≠ r.val := by omega
    simp [h1, h2]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma J_std_mul_hi {R : Type*} [CommRing R] {ℓ : ℕ} (M : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) R)
    (r : Fin ℓ) (c : Fin (2 * ℓ)) :
    (J_std R ℓ * M) (hi r) c = - M (lo r) c := by
  have hr := r.isLt
  simp only [Matrix.mul_apply, J_std_apply, lo, hi]
  rw [Finset.sum_eq_single (lo r)]
  · have h1 : r.val + ℓ + ℓ ≠ r.val := by omega
    simp [lo, h1]
  · intro x _ hx
    have hx_lt := x.isLt
    have h1 : r.val + ℓ + ℓ ≠ x.val := by omega
    have h2 : x.val + ℓ ≠ r.val + ℓ := fun heq => hx (Fin.ext (by dsimp [lo]; omega))
    rw [if_neg h1, if_neg h2, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sp_col_lo_implies_row_hi {R : Type*} [CommRing R] {ℓ : ℕ}
    {M : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) R}
    (hM : Mᵀ * J_std R ℓ * M = J_std R ℓ) (r : Fin ℓ)
    (hcol : ∀ i, M i (lo r) = (1 : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) R) i (lo r))
    (c : Fin (2 * ℓ)) :
    M (hi r) c = (1 : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) R) (hi r) c := by
  have h1 := congr_fun (congr_fun hM (lo r)) c
  rw [Matrix.mul_assoc] at h1
  change (∑ x : Fin (2 * ℓ), M x (lo r) * (J_std R ℓ * M) x c) = J_std R ℓ (lo r) c at h1
  rw [Finset.sum_eq_single (lo r)] at h1
  · rw [hcol (lo r), Matrix.one_apply_eq, one_mul, J_std_mul_lo] at h1
    rw [h1, J_std_apply, Matrix.one_apply]
    by_cases hc : (lo r).val + ℓ = c.val
    · have hci : hi r = c := Fin.ext hc
      rw [if_pos hc, if_pos hci]
    · have hci : hi r ≠ c := fun h => hc (congrArg Fin.val h)
      have h2 : c.val + ℓ ≠ (lo r).val := by dsimp [lo]; have := r.isLt; omega
      rw [if_neg hc, if_neg h2, if_neg hci]
  · intro x _ hx; rw [hcol x, Matrix.one_apply_ne hx, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sp_col_hi_implies_row_lo {R : Type*} [CommRing R] {ℓ : ℕ}
    {M : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) R}
    (hM : Mᵀ * J_std R ℓ * M = J_std R ℓ) (r : Fin ℓ)
    (hcol : ∀ i, M i (hi r) = (1 : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) R) i (hi r))
    (c : Fin (2 * ℓ)) :
    M (lo r) c = (1 : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) R) (lo r) c := by
  have h1 := congr_fun (congr_fun hM (hi r)) c
  rw [Matrix.mul_assoc] at h1
  change (∑ x : Fin (2 * ℓ), M x (hi r) * (J_std R ℓ * M) x c) = J_std R ℓ (hi r) c at h1
  rw [Finset.sum_eq_single (hi r)] at h1
  · rw [hcol (hi r), Matrix.one_apply_eq, one_mul, J_std_mul_hi] at h1
    have h2 : M (lo r) c = - J_std R ℓ (hi r) c := by
      have := congrArg Neg.neg h1; simpa using this
    rw [h2, J_std_apply, Matrix.one_apply]
    have hr := r.isLt
    have hc_lt := c.isLt
    have hne : (hi r).val + ℓ ≠ c.val := by dsimp [hi]; omega
    by_cases hc : c.val + ℓ = (hi r).val
    · have hci : lo r = c := Fin.ext (by dsimp [lo, hi] at hc ⊢; omega)
      rw [if_neg hne, if_pos hc, neg_neg, if_pos hci]
    · have hci : lo r ≠ c := fun h =>
        hc (by have := congrArg Fin.val h; dsimp [lo, hi] at this ⊢; omega)
      rw [if_neg hne, if_neg hc, neg_zero, if_neg hci]
  · intro x _ hx; rw [hcol x, Matrix.one_apply_ne hx, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sp_mul_left_preserves {k : Type*} [Field k] {ℓ : ℕ}
    {g : SL k (2 * ℓ)} (hg : g ∈ Ep_std k ℓ)
    {M : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) k} (hM : Mᵀ * J_std k ℓ * M = J_std k ℓ) :
    (g.val * M)ᵀ * J_std k ℓ * (g.val * M) = J_std k ℓ := by
  have hgsp : g.valᵀ * J_std k ℓ * g.val = J_std k ℓ :=
    (mem_Sp_sc_iff g).mp (Ep_std_le_Sp_sc k ℓ hg)
  rw [Matrix.transpose_mul]
  calc Mᵀ * g.valᵀ * J_std k ℓ * (g.val * M)
      = Mᵀ * (g.valᵀ * J_std k ℓ * g.val) * M := by simp only [Matrix.mul_assoc]
    _ = Mᵀ * J_std k ℓ * M := by rw [hgsp]
    _ = J_std k ℓ := hM

-- Step-by-step induction on n ≤ ℓ: reduce any symplectic matrix M to FixSet n
lemma sp_fixSet_step {k : Type*} [Field k] {ℓ : ℕ} {n : ℕ} (hn : n < ℓ)
    (M : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) k)
    (hM : Mᵀ * J_std k ℓ * M = J_std k ℓ) (hfix : FixSet n M) :
    ∃ g ∈ Ep_std k ℓ, FixSet (n + 1) (g.val * M) := by
  let a : Fin ℓ := ⟨n, hn⟩
  -- Helper: any matrix G ∈ Ep_std whose action fixes rows lo r, hi r (r < n) preserves FixSet n
  -- Step A: get entry (lo a, lo a) = 1
  have hstepA : ∃ gA ∈ Ep_std k ℓ, FixSet n (gA.val * M) ∧ (gA.val * M) (lo a) (lo a) = 1 := by
    -- Column lo a of M has a nonzero entry at some b ≥ n
    have hnz : ∃ b : Fin ℓ, n ≤ b.val ∧ (M (lo b) (lo a) ≠ 0 ∨ M (hi b) (lo a) ≠ 0) := by
      by_contra hall
      push Not at hall
      have hzero : ∀ i : Fin (2 * ℓ), M i (lo a) = 0 := by
        intro i
        by_cases hi1 : i.val < ℓ
        · let b : Fin ℓ := ⟨i.val, hi1⟩
          have hib : i = lo b := Fin.ext rfl
          rw [hib]
          by_cases hbn : b.val < n
          · have hr := sp_col_hi_implies_row_lo hM b (hfix b hbn).2 (lo a)
            have hba : lo b ≠ lo a := fun h => by
              have := congrArg Fin.val h; dsimp [lo, a] at this; omega
            rw [hr, Matrix.one_apply_ne hba]
          · exact (hall b (by omega)).1
        · let b : Fin ℓ := ⟨i.val - ℓ, by omega⟩
          have hib : i = hi b := Fin.ext (by dsimp [hi, b]; omega)
          rw [hib]
          by_cases hbn : b.val < n
          · have hr := sp_col_lo_implies_row_hi hM b (hfix b hbn).1 (lo a)
            rw [hr, Matrix.one_apply_ne (hi_ne_lo b a)]
          · exact (hall b (by omega)).2
      have h1 := congr_fun (congr_fun hM (lo a)) (hi a)
      rw [Matrix.mul_assoc] at h1
      change (∑ x : Fin (2 * ℓ), M x (lo a) * (J_std k ℓ * M) x (hi a)) =
        J_std k ℓ (lo a) (hi a) at h1
      have hlhs : (∑ x : Fin (2 * ℓ), M x (lo a) * (J_std k ℓ * M) x (hi a)) = 0 := by
        apply Finset.sum_eq_zero; intro x _; rw [hzero x, zero_mul]
      rw [hlhs, J_std_apply, lo, hi] at h1
      simp at h1
    obtain ⟨b, hbn, hbne⟩ := hnz
    -- Substep A1: get M1 (lo b) (lo a) ≠ 0
    have hA1 : ∃ g1 ∈ Ep_std k ℓ, FixSet n (g1.val * M) ∧ (g1.val * M) (lo b) (lo a) ≠ 0 := by
      rcases hbne with hlo | hhi
      · exact ⟨1, one_mem _, by simpa using hfix, by simpa using hlo⟩
      · refine ⟨S_op b 1, S_op_mem_Ep_std b 1, ?_, ?_⟩
        · intro r hr
          have hrb : r ≠ b := fun h => by subst h; omega
          constructor
          · intro i
            rw [S_op_mul_apply b one_ne_zero, (hfix r hr).1, (hfix r hr).1, (hfix r hr).1]
            split_ifs with h1 h2
            · subst h1; simp [hi_ne_lo, lo_eq_lo_iff, hrb.symm]
            · subst h2; simp [hi_ne_lo, lo_eq_lo_iff, hrb.symm]
            · rfl
          · intro i
            rw [S_op_mul_apply b one_ne_zero, (hfix r hr).2, (hfix r hr).2, (hfix r hr).2]
            split_ifs with h1 h2
            · subst h1; simp [lo_ne_hi, hi_eq_hi_iff, hrb.symm]
            · subst h2; simp [lo_ne_hi, hi_eq_hi_iff, hrb.symm]
            · rfl
        · rw [S_op_mul_apply b one_ne_zero]; simp [hhi]
    obtain ⟨g1, hg1, hfix1, hne1⟩ := hA1
    set M1 := g1.val * M
    -- Substep A2: get M2 (lo a) (lo a) ≠ 0
    have hA2 : ∃ g2 ∈ Ep_std k ℓ, FixSet n (g2.val * M1) ∧ (g2.val * M1) (lo a) (lo a) ≠ 0 := by
      by_cases h0 : M1 (lo a) (lo a) ≠ 0
      · exact ⟨1, one_mem _, by simpa using hfix1, by simpa using h0⟩
      · push Not at h0
        have hab : a ≠ b := fun h => by subst h; exact hne1 h0
        refine ⟨T_D hab 1, T_D_mem_Ep_std hab 1, ?_, ?_⟩
        · intro r hr
          have hra : r ≠ a := fun h => by subst h; dsimp [a] at hr; omega
          have hrb : r ≠ b := fun h => by subst h; omega
          constructor
          · intro i
            rw [T_D_mul_apply, (hfix1 r hr).1, (hfix1 r hr).1, (hfix1 r hr).1]
            simp [Matrix.one_apply, hi_ne_lo, lo_eq_lo_iff, hrb.symm]
          · intro i
            rw [T_D_mul_apply, (hfix1 r hr).2, (hfix1 r hr).2, (hfix1 r hr).2]
            simp [Matrix.one_apply, lo_ne_hi, hi_eq_hi_iff, hra.symm]
        · rw [T_D_mul_apply]; simp [h0, hi_ne_lo, hne1]
    obtain ⟨g2, hg2, hfix2, hne2⟩ := hA2
    set M2 := g2.val * M1
    let u := M2 (lo a) (lo a)
    refine ⟨D_op a u⁻¹ * (g2 * g1), mul_mem (D_op_mem_Ep_std a u⁻¹) (mul_mem hg2 hg1), ?_, ?_⟩
    · intro r hr
      have hra : r ≠ a := fun h => by subst h; dsimp [a] at hr; omega
      have hmul : (D_op a u⁻¹ * (g2 * g1)).val * M = (D_op a u⁻¹).val * M2 := by
        simp [M2, M1, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
      rw [hmul]
      constructor
      · intro i
        rw [D_op_mul_apply a (inv_ne_zero hne2), (hfix2 r hr).1, (hfix2 r hr).1, (hfix2 r hr).1]
        split_ifs with h1 h2
        · subst h1; simp [lo_eq_lo_iff, hra.symm]
        · subst h2; simp [hi_ne_lo]
        · rfl
      · intro i
        rw [D_op_mul_apply a (inv_ne_zero hne2), (hfix2 r hr).2, (hfix2 r hr).2, (hfix2 r hr).2]
        split_ifs with h1 h2
        · subst h1; simp [lo_ne_hi]
        · subst h2; simp [hi_eq_hi_iff, hra.symm]
        · rfl
    · have hmul : (D_op a u⁻¹ * (g2 * g1)).val * M = (D_op a u⁻¹).val * M2 := by
        simp [M2, M1, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
      rw [hmul, D_op_mul_apply a (inv_ne_zero hne2)]
      simp [inv_mul_cancel₀ hne2]
  obtain ⟨gA, hgA, hfixA, hA1⟩ := hstepA
  set MA := gA.val * M
  have hMAsp : MAᵀ * J_std k ℓ * MA = J_std k ℓ := sp_mul_left_preserves hgA hM
  -- Step B1: clear MA (lo b) (lo a) for all b > a using T_D b a (- MA (lo b) (lo a))
  have hB1 : ∀ S : Finset (Fin ℓ), (∀ b ∈ S, n < b.val) →
      ∃ g ∈ Ep_std k ℓ, FixSet n (g.val * MA) ∧ (g.val * MA) (lo a) (lo a) = 1 ∧
        (∀ b ∈ S, (g.val * MA) (lo b) (lo a) = 0) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _; exact ⟨1, one_mem _, by simpa using hfixA, by simpa using hA1, by simp⟩
    | @insert b S hbS ih =>
      intro hS
      obtain ⟨g0, hg0, hfix0, h01, h0clr⟩ := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
      have hbn : n < b.val := hS b (Finset.mem_insert_self b S)
      have hba : b ≠ a := fun h => by subst h; dsimp [a] at hbn; omega
      set M0 := g0.val * MA
      let t := - M0 (lo b) (lo a)
      refine ⟨T_D hba t * g0, mul_mem (T_D_mem_Ep_std hba t) hg0, ?_, ?_, ?_⟩
      · intro r hr
        have hra : r ≠ a := fun h => by subst h; dsimp [a] at hr; omega
        have hrb : r ≠ b := fun h => by subst h; omega
        have hmul : (T_D hba t * g0).val * MA = (T_D hba t).val * M0 := by
          simp [M0, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        rw [hmul]
        constructor
        · intro i
          rw [T_D_mul_apply, (hfix0 r hr).1, (hfix0 r hr).1, (hfix0 r hr).1]
          simp [Matrix.one_apply, hi_ne_lo, lo_eq_lo_iff, hra.symm]
        · intro i
          rw [T_D_mul_apply, (hfix0 r hr).2, (hfix0 r hr).2, (hfix0 r hr).2]
          simp [Matrix.one_apply, lo_ne_hi, hi_eq_hi_iff, hrb.symm]
      · have hmul : (T_D hba t * g0).val * MA = (T_D hba t).val * M0 := by
          simp [M0, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        rw [hmul, T_D_mul_apply]
        simp [lo_eq_lo_iff, hba, hi_ne_lo, h01]
      · intro c hc
        have hmul : (T_D hba t * g0).val * MA = (T_D hba t).val * M0 := by
          simp [M0, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        rw [hmul, T_D_mul_apply]
        rcases Finset.mem_insert.mp hc with rfl | hcS
        · simp [t, h01, hi_ne_lo]
        · have hbc : b ≠ c := fun h => hbS (h ▸ hcS)
          simp [lo_eq_lo_iff, hbc, hi_ne_lo, h0clr c hcS]
  obtain ⟨gB1, hgB1, hfixB1, hB1_1, hB1_clr⟩ :=
    hB1 (Finset.univ.filter fun b : Fin ℓ => n < b.val) (fun b hb => (Finset.mem_filter.mp hb).2)
  set MB1 := gB1.val * MA
  have hMB1sp : MB1ᵀ * J_std k ℓ * MB1 = J_std k ℓ := sp_mul_left_preserves hgB1 hMAsp
  have hMB1_lo : ∀ b : Fin ℓ, b ≠ a → MB1 (lo b) (lo a) = 0 := by
    intro b hba
    by_cases hbn : b.val < n
    · have hr := sp_col_hi_implies_row_lo hMB1sp b (hfixB1 b hbn).2 (lo a)
      rw [hr, Matrix.one_apply_ne (fun h => hba (lo_inj h))]
    · have hgt : n < b.val := by
        have : b.val ≠ n := fun h => hba (Fin.ext h)
        omega
      exact hB1_clr b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgt⟩)
  -- Step B2: clear MB1 (hi b) (lo a) for all b > a using T_B b a (- MB1 (hi b) (lo a))
  have hB2 : ∀ S : Finset (Fin ℓ), (∀ b ∈ S, n < b.val) →
      ∃ g ∈ Ep_std k ℓ, FixSet n (g.val * MB1) ∧
        (g.val * MB1) (lo a) (lo a) = 1 ∧
        (∀ b : Fin ℓ, b ≠ a → (g.val * MB1) (lo b) (lo a) = 0) ∧
        (∀ b ∈ S, (g.val * MB1) (hi b) (lo a) = 0) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _; exact ⟨1, one_mem _, by simpa using hfixB1, by simpa using hB1_1,
        by simpa using hMB1_lo, by simp⟩
    | @insert b S hbS ih =>
      intro hS
      obtain ⟨g0, hg0, hfix0, h01, h0lo, h0clr⟩ :=
        ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
      have hbn : n < b.val := hS b (Finset.mem_insert_self b S)
      have hba : b ≠ a := fun h => by subst h; dsimp [a] at hbn; omega
      set M0 := g0.val * MB1
      let t := - M0 (hi b) (lo a)
      refine ⟨T_B hba t * g0, mul_mem (T_B_mem_Ep_std hba t) hg0, ?_, ?_, ?_, ?_⟩
      · intro r hr
        have hra : r ≠ a := fun h => by subst h; dsimp [a] at hr; omega
        have hrb : r ≠ b := fun h => by subst h; omega
        have hmul : (T_B hba t * g0).val * MB1 = (T_B hba t).val * M0 := by
          simp [M0, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        rw [hmul]
        constructor
        · intro i
          rw [T_B_mul_apply, (hfix0 r hr).1, (hfix0 r hr).1, (hfix0 r hr).1]
          simp [Matrix.one_apply, lo_eq_lo_iff, hra.symm, hrb.symm]
        · intro i
          rw [T_B_mul_apply, (hfix0 r hr).2, (hfix0 r hr).2, (hfix0 r hr).2]
          simp [Matrix.one_apply, lo_ne_hi]
      · have hmul : (T_B hba t * g0).val * MB1 = (T_B hba t).val * M0 := by
          simp [M0, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        rw [hmul, T_B_mul_apply]; simp [hi_ne_lo, h01]
      · intro c hca
        have hmul : (T_B hba t * g0).val * MB1 = (T_B hba t).val * M0 := by
          simp [M0, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        rw [hmul, T_B_mul_apply]; simp [hi_ne_lo, h0lo c hca]
      · intro c hc
        have hmul : (T_B hba t * g0).val * MB1 = (T_B hba t).val * M0 := by
          simp [M0, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        rw [hmul, T_B_mul_apply]
        rcases Finset.mem_insert.mp hc with rfl | hcS
        · simp [t, h01, hi_eq_hi_iff, hba.symm]
        · have hbc : b ≠ c := fun h => hbS (h ▸ hcS)
          have hcn : n < c.val := hS c hc
          have hca : c ≠ a := fun h => by subst h; dsimp [a] at hcn; omega
          simp [hi_eq_hi_iff, hbc, hca.symm, h0clr c hcS]
  obtain ⟨gB2, hgB2, hfixB2, hB2_1, hB2_lo, hB2_hi⟩ :=
    hB2 (Finset.univ.filter fun b : Fin ℓ => n < b.val) (fun b hb => (Finset.mem_filter.mp hb).2)
  set MB2 := gB2.val * MB1
  have hMB2sp : MB2ᵀ * J_std k ℓ * MB2 = J_std k ℓ := sp_mul_left_preserves hgB2 hMB1sp
  -- Step B3: clear MB2 (hi a) (lo a) using T_L a (- MB2 (hi a) (lo a))
  let gB3 := T_L a (- MB2 (hi a) (lo a))
  have hgB3 : gB3 ∈ Ep_std k ℓ := T_L_mem_Ep_std a _
  set MB := (T_L a (- MB2 (hi a) (lo a))).val * MB2
  have hMBsp : MBᵀ * J_std k ℓ * MB = J_std k ℓ := sp_mul_left_preserves hgB3 hMB2sp
  have hfixB : FixSet n MB := by
    intro r hr
    have hra : r ≠ a := fun h => by subst h; dsimp [a] at hr; omega
    constructor
    · intro i
      dsimp only [MB]
      rw [T_L_mul_apply, (hfixB2 r hr).1, (hfixB2 r hr).1]
      simp [Matrix.one_apply, lo_eq_lo_iff, hra.symm]
    · intro i
      dsimp only [MB]
      rw [T_L_mul_apply, (hfixB2 r hr).2, (hfixB2 r hr).2]
      simp [Matrix.one_apply, lo_ne_hi]
  have hcol_lo : ∀ i : Fin (2 * ℓ),
      MB i (lo a) = (1 : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) k) i (lo a) := by
    intro i
    dsimp only [MB]
    rw [T_L_mul_apply, Matrix.one_apply]
    by_cases hi1 : i.val < ℓ
    · let b : Fin ℓ := ⟨i.val, hi1⟩
      have hib : i = lo b := Fin.ext rfl
      rw [hib]
      by_cases hba : b = a
      · rw [hba]; simp [hi_ne_lo, hB2_1]
      · simp [hi_ne_lo, hB2_lo b hba, lo_eq_lo_iff, hba]
    · let b : Fin ℓ := ⟨i.val - ℓ, by omega⟩
      have hib : i = hi b := Fin.ext (by dsimp [hi, b]; omega)
      rw [hib]
      by_cases hba : b = a
      · rw [hba]; simp [hB2_1, hi_ne_lo]
      · have hzero : MB2 (hi b) (lo a) = 0 := by
          by_cases hbn : b.val < n
          · have hr := sp_col_lo_implies_row_hi hMB2sp b (hfixB2 b hbn).1 (lo a)
            rw [hr, Matrix.one_apply_ne (hi_ne_lo b a)]
          · have hgt : n < b.val := by
              have : b.val ≠ n := fun h => hba (Fin.ext h)
              omega
            exact hB2_hi b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgt⟩)
        simp [hi_eq_hi_iff, Ne.symm hba, hzero, hi_ne_lo]
  have hMB_hia : MB (hi a) (hi a) = 1 := by
    have hr := sp_col_lo_implies_row_hi hMBsp a hcol_lo (hi a)
    simpa using hr
  -- Step C1: clear MB (hi b) (hi a) for all b > a using T_D a b (MB (hi b) (hi a))
  have hC1 : ∀ S : Finset (Fin ℓ), (∀ b ∈ S, n < b.val) →
      ∃ g ∈ Ep_std k ℓ, FixSet n (g.val * MB) ∧
        (∀ i, (g.val * MB) i (lo a) = (1 : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) k) i (lo a)) ∧
        (g.val * MB) (hi a) (hi a) = 1 ∧
        (∀ b ∈ S, (g.val * MB) (hi b) (hi a) = 0) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _; exact ⟨1, one_mem _, by simpa using hfixB, by simpa using hcol_lo,
        by simpa using hMB_hia, by simp⟩
    | @insert b S hbS ih =>
      intro hS
      obtain ⟨g0, hg0, hfix0, h0col, h01, h0clr⟩ :=
        ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
      have hbn : n < b.val := hS b (Finset.mem_insert_self b S)
      have hab : a ≠ b := fun h => by subst h; dsimp [a] at hbn; omega
      set M0 := g0.val * MB
      let t := M0 (hi b) (hi a)
      refine ⟨T_D hab t * g0, mul_mem (T_D_mem_Ep_std hab t) hg0, ?_, ?_, ?_, ?_⟩
      · intro r hr
        have hra : r ≠ a := fun h => by subst h; dsimp [a] at hr; omega
        have hrb : r ≠ b := fun h => by subst h; omega
        have hmul : (T_D hab t * g0).val * MB = (T_D hab t).val * M0 := by
          simp [M0, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        rw [hmul]
        constructor
        · intro i
          rw [T_D_mul_apply, (hfix0 r hr).1, (hfix0 r hr).1, (hfix0 r hr).1]
          simp [Matrix.one_apply, hi_ne_lo, lo_eq_lo_iff, hrb.symm]
        · intro i
          rw [T_D_mul_apply, (hfix0 r hr).2, (hfix0 r hr).2, (hfix0 r hr).2]
          simp [Matrix.one_apply, lo_ne_hi, hi_eq_hi_iff, hra.symm]
      · intro i
        have hmul : (T_D hab t * g0).val * MB = (T_D hab t).val * M0 := by
          simp [M0, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        rw [hmul, T_D_mul_apply, h0col (lo b), h0col (hi a)]
        simp [Matrix.one_apply, hi_ne_lo, lo_eq_lo_iff, hab.symm, h0col i]
      · have hmul : (T_D hab t * g0).val * MB = (T_D hab t).val * M0 := by
          simp [M0, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        rw [hmul, T_D_mul_apply]
        simp [lo_ne_hi, hi_eq_hi_iff, hab.symm, h01]
      · intro c hc
        have hmul : (T_D hab t * g0).val * MB = (T_D hab t).val * M0 := by
          simp [M0, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        rw [hmul, T_D_mul_apply]
        rcases Finset.mem_insert.mp hc with rfl | hcS
        · simp [t, h01, lo_ne_hi]
        · have hbc : b ≠ c := fun h => hbS (h ▸ hcS)
          simp [lo_ne_hi, hi_eq_hi_iff, hbc, h0clr c hcS]
  obtain ⟨gC1, hgC1, hfixC1, hC1_col, hC1_1, hC1_clr⟩ :=
    hC1 (Finset.univ.filter fun b : Fin ℓ => n < b.val) (fun b hb => (Finset.mem_filter.mp hb).2)
  set MC1 := gC1.val * MB
  have hMC1sp : MC1ᵀ * J_std k ℓ * MC1 = J_std k ℓ := sp_mul_left_preserves hgC1 hMBsp
  have hMC1_hi : ∀ b : Fin ℓ, b ≠ a → MC1 (hi b) (hi a) = 0 := by
    intro b hba
    by_cases hbn : b.val < n
    · have hr := sp_col_lo_implies_row_hi hMC1sp b (hfixC1 b hbn).1 (hi a)
      rw [hr, Matrix.one_apply_ne (fun h => hba (hi_inj h))]
    · have hgt : n < b.val := by
        have : b.val ≠ n := fun h => hba (Fin.ext h)
        omega
      exact hC1_clr b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgt⟩)
  -- Step C2: clear MC1 (lo b) (hi a) for all b > a using T_S b a (- MC1 (lo b) (hi a))
  have hC2 : ∀ S : Finset (Fin ℓ), (∀ b ∈ S, n < b.val) →
      ∃ g ∈ Ep_std k ℓ, FixSet n (g.val * MC1) ∧
        (∀ i, (g.val * MC1) i (lo a) = (1 : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) k) i (lo a)) ∧
        (g.val * MC1) (hi a) (hi a) = 1 ∧
        (∀ b : Fin ℓ, b ≠ a → (g.val * MC1) (hi b) (hi a) = 0) ∧
        (∀ b ∈ S, (g.val * MC1) (lo b) (hi a) = 0) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _; exact ⟨1, one_mem _, by simpa using hfixC1, by simpa using hC1_col,
        by simpa using hC1_1, by simpa using hMC1_hi, by simp⟩
    | @insert b S hbS ih =>
      intro hS
      obtain ⟨g0, hg0, hfix0, h0col, h01, h0hi, h0clr⟩ :=
        ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
      have hbn : n < b.val := hS b (Finset.mem_insert_self b S)
      have hba : b ≠ a := fun h => by subst h; dsimp [a] at hbn; omega
      set M0 := g0.val * MC1
      let t := - M0 (lo b) (hi a)
      refine ⟨T_S hba t * g0, mul_mem (T_S_mem_Ep_std hba t) hg0, ?_, ?_, ?_, ?_, ?_⟩
      · intro r hr
        have hra : r ≠ a := fun h => by subst h; dsimp [a] at hr; omega
        have hrb : r ≠ b := fun h => by subst h; omega
        have hmul : (T_S hba t * g0).val * MC1 = (T_S hba t).val * M0 := by
          simp [M0, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        rw [hmul]
        constructor
        · intro i
          rw [T_S_mul_apply, (hfix0 r hr).1, (hfix0 r hr).1, (hfix0 r hr).1]
          simp [Matrix.one_apply, hi_ne_lo]
        · intro i
          rw [T_S_mul_apply, (hfix0 r hr).2, (hfix0 r hr).2, (hfix0 r hr).2]
          simp [Matrix.one_apply, hi_eq_hi_iff, hra.symm, hrb.symm]
      · intro i
        have hmul : (T_S hba t * g0).val * MC1 = (T_S hba t).val * M0 := by
          simp [M0, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        rw [hmul, T_S_mul_apply, h0col (hi a), h0col (hi b)]
        simp [Matrix.one_apply, hi_ne_lo, h0col i]
      · have hmul : (T_S hba t * g0).val * MC1 = (T_S hba t).val * M0 := by
          simp [M0, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        rw [hmul, T_S_mul_apply]; simp [lo_ne_hi, h01]
      · intro c hca
        have hmul : (T_S hba t * g0).val * MC1 = (T_S hba t).val * M0 := by
          simp [M0, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        rw [hmul, T_S_mul_apply]; simp [lo_ne_hi, h0hi c hca]
      · intro c hc
        have hmul : (T_S hba t * g0).val * MC1 = (T_S hba t).val * M0 := by
          simp [M0, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        rw [hmul, T_S_mul_apply]
        rcases Finset.mem_insert.mp hc with rfl | hcS
        · simp [t, h01, lo_eq_lo_iff, hba.symm]
        · have hbc : b ≠ c := fun h => hbS (h ▸ hcS)
          have hcn : n < c.val := hS c hc
          have hca : c ≠ a := fun h => by subst h; dsimp [a] at hcn; omega
          simp [lo_eq_lo_iff, hbc, hca.symm, h0clr c hcS]
  obtain ⟨gC2, hgC2, hfixC2, hC2_col, hC2_1, hC2_hi, hC2_lo⟩ :=
    hC2 (Finset.univ.filter fun b : Fin ℓ => n < b.val) (fun b hb => (Finset.mem_filter.mp hb).2)
  set MC2 := gC2.val * MC1
  have hMC2sp : MC2ᵀ * J_std k ℓ * MC2 = J_std k ℓ := sp_mul_left_preserves hgC2 hMC1sp
  -- Step C3: clear MC2 (lo a) (hi a) using T_U a (- MC2 (lo a) (hi a))
  let gC3 := T_U a (- MC2 (lo a) (hi a))
  have hgC3 : gC3 ∈ Ep_std k ℓ := T_U_mem_Ep_std a _
  let gTot := gC3 * (gC2 * (gC1 * (gB3 * (gB2 * (gB1 * gA)))))
  have hgTot : gTot ∈ Ep_std k ℓ :=
    mul_mem hgC3 (mul_mem hgC2 (mul_mem hgC1 (mul_mem hgB3 (mul_mem hgB2 (mul_mem hgB1 hgA)))))
  have hTot_eq : gTot.val * M = (T_U a (- MC2 (lo a) (hi a))).val * MC2 := by
    simp [gTot, gC3, gB3, MC2, MC1, MB, MB2, MB1, MA,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
  refine ⟨gTot, hgTot, ?_⟩
  rw [hTot_eq]
  intro r hr
  by_cases hrn : r.val < n
  · have hra : r ≠ a := fun h => by subst h; dsimp [a] at hrn; omega
    constructor
    · intro i
      rw [T_U_mul_apply, (hfixC2 r hrn).1, (hfixC2 r hrn).1]
      simp [Matrix.one_apply, hi_ne_lo]
    · intro i
      rw [T_U_mul_apply, (hfixC2 r hrn).2, (hfixC2 r hrn).2]
      simp [Matrix.one_apply, hi_eq_hi_iff, hra.symm]
  · have hra : r = a := Fin.ext (by dsimp [a]; omega)
    rw [hra]
    constructor
    · intro i
      rw [T_U_mul_apply, hC2_col (hi a)]
      simp [Matrix.one_apply, hi_ne_lo, hC2_col i]
    · intro i
      rw [T_U_mul_apply, Matrix.one_apply]
      by_cases hi1 : i.val < ℓ
      · let b : Fin ℓ := ⟨i.val, hi1⟩
        have hib : i = lo b := Fin.ext rfl
        rw [hib]
        by_cases hba : b = a
        · rw [hba]; simp [hC2_1, lo_ne_hi]
        · have hzero : MC2 (lo b) (hi a) = 0 := by
            by_cases hbn : b.val < n
            · have hr2 := sp_col_hi_implies_row_lo hMC2sp b (hfixC2 b hbn).2 (hi a)
              rw [hr2, Matrix.one_apply_ne (lo_ne_hi b a)]
            · have hgt : n < b.val := by
                have : b.val ≠ n := fun h => hba (Fin.ext h)
                omega
              exact hC2_lo b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgt⟩)
          simp [lo_eq_lo_iff, Ne.symm hba, hzero, lo_ne_hi]
      · let b : Fin ℓ := ⟨i.val - ℓ, by omega⟩
        have hib : i = hi b := Fin.ext (by dsimp [hi, b]; omega)
        rw [hib]
        by_cases hba : b = a
        · rw [hba]; simp [lo_ne_hi, hC2_1]
        · simp [lo_ne_hi, hC2_hi b hba, hi_eq_hi_iff, hba]

theorem sp_mat_mem_Ep_std {k : Type*} [Field k] {ℓ : ℕ}
    (M : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) k)
    (hM : Mᵀ * J_std k ℓ * M = J_std k ℓ) :
    ∃ g ∈ Ep_std k ℓ, g.val = M := by
  have hind : ∀ n : ℕ, n ≤ ℓ → ∃ g ∈ Ep_std k ℓ, FixSet n (g.val * M) := by
    intro n
    induction n with
    | zero =>
      intro _; refine ⟨1, one_mem _, fun r hr => absurd hr (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn
      obtain ⟨g0, hg0, hfix0⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨g1, hg1, hfix1⟩ :=
        sp_fixSet_step hn (g0.val * M) (sp_mul_left_preserves hg0 hM) hfix0
      refine ⟨g1 * g0, mul_mem hg1 hg0, ?_⟩
      simpa [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc] using hfix1
  obtain ⟨g, hg, hfix⟩ := hind ℓ le_rfl
  have h1 : g.val * M = 1 := by
    ext i j
    by_cases hj : j.val < ℓ
    · let r : Fin ℓ := ⟨j.val, hj⟩
      have hjr : j = lo r := Fin.ext rfl
      rw [hjr]; exact (hfix r r.isLt).1 i
    · let r : Fin ℓ := ⟨j.val - ℓ, by omega⟩
      have hjr : j = hi r := Fin.ext (by dsimp [hi, r]; omega)
      rw [hjr]; exact (hfix r r.isLt).2 i
  refine ⟨g⁻¹, inv_mem hg, ?_⟩
  calc (g⁻¹ : SL k (2 * ℓ)).val = (g⁻¹ : SL k (2 * ℓ)).val * (g.val * M) := by rw [h1, mul_one]
    _ = ((g⁻¹ : SL k (2 * ℓ)).val * g.val) * M := by rw [Matrix.mul_assoc]
    _ = M := by rw [SL_inv_mul_val, one_mul]

/-- Every symplectic matrix over any field has determinant 1 (no Pfaffians needed!). -/
theorem sp_mat_det_eq_one {k : Type*} [Field k] {ℓ : ℕ}
    (M : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) k)
    (hM : Mᵀ * J_std k ℓ * M = J_std k ℓ) :
    M.det = 1 := by
  obtain ⟨g, _, hgv⟩ := sp_mat_mem_Ep_std M hM
  rw [← hgv]; exact g.prop

theorem J_mat_symplectic_det_eq_one {k : Type*} [Field k] {ℓ : ℕ}
    (M : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) k)
    (hM : Mᵀ * J_mat k (2 * ℓ) * M = J_mat k (2 * ℓ)) :
    M.det = 1 := by
  let M' := (P_mat k ℓ)ᵀ * M * P_mat k ℓ
  have hM' : M'ᵀ * J_std k ℓ * M' = J_std k ℓ := by
    rw [← P_mat_conj_J_mat k ℓ]
    dsimp [M']
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hmul : P_mat k ℓ * ((P_mat k ℓ)ᵀ * (J_mat k (2 * ℓ) * (P_mat k ℓ *
        ((P_mat k ℓ)ᵀ * (M * P_mat k ℓ))))) = J_mat k (2 * ℓ) * (M * P_mat k ℓ) := by
      rw [← Matrix.mul_assoc (P_mat k ℓ), P_mat_mul_transpose, one_mul,
        ← Matrix.mul_assoc (P_mat k ℓ), P_mat_mul_transpose, one_mul]
    rw [hmul]
    have hM2 : Mᵀ * (J_mat k (2 * ℓ) * M) = J_mat k (2 * ℓ) := by
      simpa [Matrix.mul_assoc] using hM
    rw [← Matrix.mul_assoc (J_mat k (2 * ℓ)), ← Matrix.mul_assoc Mᵀ, hM2]
  have hdet : M'.det = 1 := sp_mat_det_eq_one M' hM'
  dsimp [M'] at hdet
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm (P_mat k ℓ)ᵀ.det, mul_assoc,
    ← Matrix.det_mul, P_mat_transpose_mul, Matrix.det_one, mul_one] at hdet
  exact hdet

theorem Ep_std_eq_Sp_sc (k : Type*) [Field k] (ℓ : ℕ) : Ep_std k ℓ = Sp_sc k ℓ := by
  apply le_antisymm (Ep_std_le_Sp_sc k ℓ)
  intro g hg
  obtain ⟨g', hg', hgv⟩ := sp_mat_mem_Ep_std g.val ((mem_Sp_sc_iff g).mp hg)
  have : g' = g := Subtype.ext hgv
  rwa [← this]

theorem elemTwistedSL_eq_fullFixedSL_field (k : Type*) [Field k] (ℓ : ℕ) :
    ElemTwistedSL k (2 * ℓ) (RingEquiv.refl k) = FullFixedSL k (2 * ℓ) (RingEquiv.refl k) := by
  apply le_antisymm (elemTwistedSL_le_fullFixedSL (fun _ => rfl))
  intro g hg
  have h1 : conjP k ℓ g ∈ Sp_sc k ℓ := (conjP_mem_Sp_sc_iff k ℓ g).mpr hg
  rw [← Ep_std_eq_Sp_sc] at h1
  rcases h1 with ⟨g', hg', heq⟩
  have : g' = g := (conjP k ℓ).injective heq
  rwa [← this]

theorem elemTwistedQuot_eq_imTwistedQuot_field (k : Type*) [Field k] (ℓ d : ℕ) :
    ElemTwistedQuot k (2 * ℓ) (RingEquiv.refl k) d =
      ImTwistedQuot k (2 * ℓ) (RingEquiv.refl k) d := by
  unfold ElemTwistedQuot ImTwistedQuot
  rw [elemTwistedSL_eq_fullFixedSL_field]

-- -----------------------------------------------------------------------------
-- Section 4: Unipotent scalar-commutator lemma, centers, and perfectness
-- -----------------------------------------------------------------------------

/-- If `A` is invertible, `N^2 = 0`, `N ≠ 0`, and `A (1 + N) = c • ((1 + N) A)`, then `c = 1`
and `A N = N A` (works in EVERY characteristic!). -/
lemma unipotent_comm_of_sq_zero {k : Type*} [Field k] {m : ℕ}
    {A B N : Matrix (Fin m) (Fin m) k} (hAB : A * B = 1) (hBA : B * A = 1)
    (hN2 : N * N = 0) (hNne : N ≠ 0) {c : k}
    (hcomm : A * (1 + N) = c • ((1 + N) * A)) :
    c = 1 ∧ A * N = N * A := by
  have hM : A * N * B = (c - 1) • (1 : Matrix (Fin m) (Fin m) k) + c • N := by
    have h1 : A * (1 + N) * B = c • ((1 + N) * A) * B := congrArg (· * B) hcomm
    simp only [mul_add, add_mul, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_assoc, hAB] at h1
    have h2 : A * B + A * (N * B) = c • (1 : Matrix (Fin m) (Fin m) k) + c • N := by
      simpa [Matrix.mul_assoc, hAB, smul_add] using h1
    rw [hAB, ← Matrix.mul_assoc] at h2
    calc A * N * B = (1 + A * N * B) - 1 := by abel
      _ = (c • (1 : Matrix (Fin m) (Fin m) k) + c • N) - 1 := by rw [h2]
      _ = (c - 1) • 1 + c • N := by rw [sub_smul, one_smul]; abel
  have hM2 : (A * N * B) * (A * N * B) = 0 := by
    calc (A * N * B) * (A * N * B)
        = A * N * (B * A) * N * B := by simp only [Matrix.mul_assoc]
      _ = A * (N * N) * B := by rw [hBA, mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hN2, Matrix.mul_zero, Matrix.zero_mul]
  rw [hM] at hM2
  have hM2N : (((c - 1) • (1 : Matrix (Fin m) (Fin m) k) + c • N) *
      ((c - 1) • 1 + c • N)) * N = 0 := by rw [hM2, Matrix.zero_mul]
  have hsq : ((c - 1) * (c - 1)) • N = 0 := by
    simpa [mul_add, add_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, hN2, Matrix.mul_assoc] using hM2N
  have hc1 : c = 1 := by
    rcases smul_eq_zero.mp hsq with h0 | h0
    · exact sub_eq_zero.mp (mul_self_eq_zero.mp h0)
    · exact absurd h0 hNne
  refine ⟨hc1, ?_⟩
  rw [hc1, one_smul] at hcomm
  simp only [mul_add, add_mul, mul_one, one_mul] at hcomm
  exact add_left_cancel hcomm

/-- Cube version (`N^3 = 0, N^2 ≠ 0`), also works in EVERY characteristic (for odd-dim `SU_m`). -/
lemma unipotent_comm_of_cube_zero {k : Type*} [Field k] {m : ℕ}
    {A B N : Matrix (Fin m) (Fin m) k} (hAB : A * B = 1) (hBA : B * A = 1)
    (hN3 : N * N * N = 0) (hN2ne : N * N ≠ 0) {c : k}
    (hcomm : A * (1 + N) = c • ((1 + N) * A)) :
    c = 1 ∧ A * N = N * A := by
  have hM : A * N * B = (c - 1) • (1 : Matrix (Fin m) (Fin m) k) + c • N := by
    have h1 : A * (1 + N) * B = c • ((1 + N) * A) * B := congrArg (· * B) hcomm
    have h2 : A * B + A * (N * B) = c • (1 : Matrix (Fin m) (Fin m) k) + c • N := by
      simpa [mul_add, add_mul, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_assoc,
        hAB, smul_add] using h1
    rw [hAB, ← Matrix.mul_assoc] at h2
    calc A * N * B = (1 + A * N * B) - 1 := by abel
      _ = (c • (1 : Matrix (Fin m) (Fin m) k) + c • N) - 1 := by rw [h2]
      _ = (c - 1) • 1 + c • N := by rw [sub_smul, one_smul]; abel
  have hM3 : (A * N * B) * (A * N * B) * (A * N * B) = 0 := by
    calc (A * N * B) * (A * N * B) * (A * N * B)
        = A * N * (B * A) * N * (B * A) * N * B := by simp only [Matrix.mul_assoc]
      _ = A * (N * N * N) * B := by rw [hBA, mul_one, mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hN3, Matrix.mul_zero, Matrix.zero_mul]
  rw [hM] at hM3
  have hM3N2 : (((c - 1) • (1 : Matrix (Fin m) (Fin m) k) + c • N) *
      ((c - 1) • 1 + c • N) * ((c - 1) • 1 + c • N)) * (N * N) = 0 := by
    rw [hM3, Matrix.zero_mul]
  have hN4 : N * (N * (N * N)) = 0 := by
    have : N * (N * (N * N)) = (N * N * N) * N := by simp only [Matrix.mul_assoc]
    rw [this, hN3, Matrix.zero_mul]
  have hN5 : N * (N * (N * (N * N))) = 0 := by rw [hN4, Matrix.mul_zero]
  have hcube : ((c - 1) * (c - 1) * (c - 1)) • (N * N) = 0 := by
    have h3' : N * (N * N) = 0 := by simpa [Matrix.mul_assoc] using hN3
    simpa [mul_add, add_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, h3', hN4, hN5, Matrix.mul_assoc] using hM3N2
  have hc1 : c = 1 := by
    rcases smul_eq_zero.mp hcube with h0 | h0
    · rcases mul_eq_zero.mp h0 with h1 | h1
      · exact sub_eq_zero.mp (mul_self_eq_zero.mp h1)
      · exact sub_eq_zero.mp h1
    · exact absurd h0 hN2ne
  refine ⟨hc1, ?_⟩
  rw [hc1, one_smul] at hcomm
  simp only [mul_add, add_mul, mul_one, one_mul] at hcomm
  exact add_left_cancel hcomm

lemma elemMat_ne_zero {k : Type*} [Field k] {m : ℕ} (i j : Fin m) :
    elemMat k i j ≠ 0 := by
  intro h
  have := congr_fun (congr_fun h i) j
  simp [elemMat_apply] at this

/-- Any matrix in `Sp_sc k ℓ` (`ℓ ≥ 2`) that commutes up to scalars with all of `Sp_sc k ℓ`
is scalar `u • 1` with `u ^ 2 = 1`. -/
lemma sp_scalar_of_comm_up_to_scalar {k : Type*} [Field k] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (g : Sp_sc k ℓ)
    (hcomm : ∀ u : Sp_sc k ℓ, ∃ c : k, g.val.val * u.val.val = c • (u.val.val * g.val.val)) :
    g ∈ (Z_d k (2 * ℓ) 2).subgroupOf (Sp_sc k ℓ) := by
  have hAB : g.val.val * (g.val⁻¹ : SL k (2 * ℓ)).val = 1 := SL_mul_inv_val g.val
  have hBA : (g.val⁻¹ : SL k (2 * ℓ)).val * g.val.val = 1 := SL_inv_mul_val g.val
  have hcomm_U : ∀ a : Fin ℓ, g.val.val * elemMat k (lo a) (hi a) =
      elemMat k (lo a) (hi a) * g.val.val := by
    intro a
    obtain ⟨c, hc⟩ := hcomm ⟨T_U a 1, Ep_std_le_Sp_sc k ℓ (T_U_mem_Ep_std a 1)⟩
    have hc' : g.val.val * (1 + elemMat k (lo a) (hi a)) =
        c • ((1 + elemMat k (lo a) (hi a)) * g.val.val) := by
      simpa [T_U] using hc
    exact (unipotent_comm_of_sq_zero hAB hBA
      (elemMat_mul_elemMat_of_ne (hi_ne_lo a a)) (elemMat_ne_zero _ _) hc').2
  have hcomm_L : ∀ a : Fin ℓ, g.val.val * elemMat k (hi a) (lo a) =
      elemMat k (hi a) (lo a) * g.val.val := by
    intro a
    obtain ⟨c, hc⟩ := hcomm ⟨T_L a 1, Ep_std_le_Sp_sc k ℓ (T_L_mem_Ep_std a 1)⟩
    have hc' : g.val.val * (1 + elemMat k (hi a) (lo a)) =
        c • ((1 + elemMat k (hi a) (lo a)) * g.val.val) := by
      simpa [T_L] using hc
    exact (unipotent_comm_of_sq_zero hAB hBA
      (elemMat_mul_elemMat_of_ne (lo_ne_hi a a)) (elemMat_ne_zero _ _) hc').2
  have hcomm_D : ∀ {a b : Fin ℓ} (hab : a ≠ b),
      g.val.val * (elemMat k (lo a) (lo b) - elemMat k (hi b) (hi a)) =
        (elemMat k (lo a) (lo b) - elemMat k (hi b) (hi a)) * g.val.val := by
    intro a b hab
    obtain ⟨c, hc⟩ := hcomm ⟨T_D hab 1, Ep_std_le_Sp_sc k ℓ (T_D_mem_Ep_std hab 1)⟩
    let N := elemMat k (lo a) (lo b) - elemMat k (hi b) (hi a)
    have hN2 : N * N = 0 := by
      dsimp [N]
      simp [mul_sub, sub_mul, elemMat_mul_elemMat_of_ne (fun h => hab.symm (lo_inj h)),
        elemMat_mul_elemMat_of_ne (lo_ne_hi b b), elemMat_mul_elemMat_of_ne (hi_ne_lo a a),
        elemMat_mul_elemMat_of_ne (fun h => hab (hi_inj h))]
    have hNne : N ≠ 0 := by
      intro h0
      have := congr_fun (congr_fun h0 (lo a)) (lo b)
      simp [N, elemMat_apply, hi_ne_lo] at this
    have hc' : g.val.val * (1 + N) = c • ((1 + N) * g.val.val) := by
      have hTd : (T_D hab (1 : k)).val = 1 + N := by
        change 1 + (1 : k) • elemMat k (lo a) (lo b) + (-1 : k) • elemMat k (hi b) (hi a) = _
        simp [N, sub_eq_add_neg, add_assoc]
      rw [← hTd]; exact hc
    exact (unipotent_comm_of_sq_zero hAB hBA hN2 hNne hc').2
  -- Extract diagonal entries and off-diagonal zeros
  have hdiag : ∀ i j : Fin (2 * ℓ), i ≠ j → g.val.val i j = 0 := by
    intro i j hij
    by_cases hj : j.val < ℓ
    · let a : Fin ℓ := ⟨j.val, hj⟩
      have hja : j = lo a := Fin.ext rfl
      rw [hja] at hij ⊢
      have := congr_fun (congr_fun (hcomm_U a) i) (hi a)
      simp only [Matrix.mul_apply, elemMat_apply] at this
      rw [Finset.sum_eq_single (lo a), Finset.sum_eq_single (hi a)] at this
      · simp [Ne.symm hij] at this; exact this
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · let a : Fin ℓ := ⟨j.val - ℓ, by omega⟩
      have hja : j = hi a := Fin.ext (by dsimp [hi, a]; omega)
      rw [hja] at hij ⊢
      have := congr_fun (congr_fun (hcomm_L a) i) (lo a)
      simp only [Matrix.mul_apply, elemMat_apply] at this
      rw [Finset.sum_eq_single (hi a), Finset.sum_eq_single (lo a)] at this
      · simp [Ne.symm hij] at this; exact this
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hlo_hi : ∀ a : Fin ℓ, g.val.val (lo a) (lo a) = g.val.val (hi a) (hi a) := by
    intro a
    have := congr_fun (congr_fun (hcomm_U a) (lo a)) (hi a)
    simp only [Matrix.mul_apply, elemMat_apply] at this
    rw [Finset.sum_eq_single (lo a), Finset.sum_eq_single (hi a)] at this
    · simpa using this
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlo_lo : ∀ a b : Fin ℓ, g.val.val (lo a) (lo a) = g.val.val (lo b) (lo b) := by
    intro a b
    by_cases hab : a = b
    · subst hab; rfl
    · have hD := hcomm_D hab
      rw [mul_sub, sub_mul] at hD
      have := congr_fun (congr_fun hD (lo a)) (lo b)
      simp only [Matrix.sub_apply, Matrix.mul_apply, elemMat_apply] at this
      have h1 : (∑ x, g.val.val (lo a) x * if lo a = x ∧ True then (1 : k) else 0) =
          g.val.val (lo a) (lo a) := by
        rw [Finset.sum_eq_single (lo a)]; · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : (∑ x, g.val.val (lo a) x * if hi b = x ∧ hi a = lo b then (1 : k) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _; simp [hi_ne_lo]
      have h3 : (∑ x, (if True ∧ lo b = x then (1 : k) else 0) * g.val.val x (lo b)) =
          g.val.val (lo b) (lo b) := by
        rw [Finset.sum_eq_single (lo b)]; · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h4 :
          (∑ x, (if hi b = lo a ∧ hi a = x then (1 : k) else 0) * g.val.val x (lo b)) = 0 := by
        apply Finset.sum_eq_zero; intro x _; simp [hi_ne_lo]
      rw [h1, h2, h3, h4, sub_zero, sub_zero] at this
      exact this
  let a0 : Fin ℓ := ⟨0, by omega⟩
  let u : k := g.val.val (lo a0) (lo a0)
  have hgu : g.val.val = u • (1 : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) k) := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      by_cases hi1 : i.val < ℓ
      · let b : Fin ℓ := ⟨i.val, hi1⟩
        have hib : i = lo b := Fin.ext rfl
        rw [hib]; exact (hlo_lo a0 b).symm
      · let b : Fin ℓ := ⟨i.val - ℓ, by omega⟩
        have hib : i = hi b := Fin.ext (by dsimp [hi, b]; omega)
        rw [hib, ← hlo_hi b]; exact (hlo_lo a0 b).symm
    · simp [hij, hdiag i j hij]
  have hsp : g.val.valᵀ * J_std k ℓ * g.val.val = J_std k ℓ := (mem_Sp_sc_iff g.val).mp g.prop
  rw [hgu] at hsp
  have hu2 : u ^ 2 = 1 := by
    have : (u * u) • J_std k ℓ = (1 : k) • J_std k ℓ := by
      simpa [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        one_mul, mul_one] using hsp
    rw [sq]; exact smul_J_std_inj (by omega) this
  rw [Subgroup.mem_subgroupOf, mem_Z_d_iff (by omega : 0 < 2)]
  exact ⟨u, hu2, hgu⟩

lemma center_Sp_sc {k : Type*} [Field k] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Subgroup.center (Sp_sc k ℓ) = (Z_d k (2 * ℓ) 2).subgroupOf (Sp_sc k ℓ) := by
  apply le_antisymm
  · intro g hg
    apply sp_scalar_of_comm_up_to_scalar hℓ g
    intro u
    refine ⟨1, ?_⟩
    rw [one_smul]
    have hmul := (Subgroup.mem_center_iff.mp hg) u
    exact congrArg (fun x : Sp_sc k ℓ => x.val.val) hmul.symm
  · intro g hg
    rw [Subgroup.mem_subgroupOf, mem_Z_d_iff (by omega : 0 < 2)] at hg
    rcases hg with ⟨u, _, hgu⟩
    rw [Subgroup.mem_center_iff]
    intro h
    apply Subtype.ext; apply Subtype.ext
    change h.val.val * g.val.val = g.val.val * h.val.val
    rw [hgu, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]

lemma center_Sp_ad {k : Type*} [Field k] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Subgroup.center (Sp_ad k ℓ) = ⊥ := by
  rw [eq_bot_iff]
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
  apply sp_scalar_of_comm_up_to_scalar hℓ g
  intro u
  have hcomm : QuotientGroup.mk (u * g) = (QuotientGroup.mk (g * u) : Sp_ad k ℓ) := by
    have := (Subgroup.mem_center_iff.mp hq) (QuotientGroup.mk u)
    simpa [QuotientGroup.mk_mul] using this
  have hmem : (u * g)⁻¹ * (g * u) ∈ (Z_d k (2 * ℓ) 2).subgroupOf (Sp_sc k ℓ) := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hcomm,
      inv_mul_cancel]
  rw [Subgroup.mem_subgroupOf, mem_Z_d_iff (by omega : 0 < 2)] at hmem
  rcases hmem with ⟨c, _, hc⟩
  refine ⟨c, ?_⟩
  have h1 : (g * u).val.val = (u * g).val.val * ((u * g)⁻¹ * (g * u)).val.val := by
    have : g * u = (u * g) * ((u * g)⁻¹ * (g * u)) := by group
    exact congrArg (fun x : Sp_sc k ℓ => x.val.val) this
  rw [hc, Matrix.mul_smul, mul_one] at h1
  simpa [Matrix.SpecialLinearGroup.coe_mul] using h1

lemma neg_one_mem_Sp_sc (R : Type*) [CommRing R] (ℓ : ℕ) :
    (⟨(-1 : R) • (1 : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) R), by
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, pow_mul]; norm_num⟩ :
      SL R (2 * ℓ)) ∈ Sp_sc R ℓ := by
  apply Subgroup.subset_closure
  change ((-1 : R) • (1 : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) R))ᵀ * J_std R ℓ *
    ((-1 : R) • (1 : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) R)) = J_std R ℓ
  simp

noncomputable def spScEquivSpAdOfCharTwo {k : Type*} [Field k] {ℓ : ℕ}
    (hchar : ringChar k = 2) :
    Sp_sc k ℓ ≃* Sp_ad k ℓ := by
  have hbot : (Z_d k (2 * ℓ) 2).subgroupOf (Sp_sc k ℓ) = ⊥ := by
    ext ⟨g, hg⟩
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_bot, Subtype.ext_iff]
    rw [mem_Z_d_iff (by omega : 0 < 2)]
    constructor
    · rintro ⟨u, hu2, hgu⟩
      have h2 : (2 : k) = 0 := by
        have := ringChar.spec k 2
        rw [hchar] at this
        simpa using this.mpr dvd_rfl
      have hsub : (u - 1) ^ 2 = 0 := by
        calc (u - 1) ^ 2 = u ^ 2 - 2 * u + 1 := by ring
          _ = 1 - 0 * u + 1 := by rw [hu2, h2]
          _ = 2 := by ring
          _ = 0 := h2
      have hu1 : u = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)
      apply Subtype.ext; rw [hgu, hu1, one_smul]; rfl
    · intro h; subst h; exact ⟨1, one_pow 2, by simp⟩
  exact QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hbot.symm)

lemma center_card_eq_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (Subgroup.center G) = Nat.card (Subgroup.center H) := by
  let ec : Subgroup.center G ≃ Subgroup.center H :=
    { toFun := fun ⟨x, hx⟩ => ⟨e x, by
        rw [Subgroup.mem_center_iff]
        intro y
        have := (Subgroup.mem_center_iff.mp hx) (e.symm y)
        have h2 := congrArg e this
        simpa using h2⟩
      invFun := fun ⟨y, hy⟩ => ⟨e.symm y, by
        rw [Subgroup.mem_center_iff]
        intro x
        have := (Subgroup.mem_center_iff.mp hy) (e x)
        have h2 := congrArg e.symm this
        simpa using h2⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (e.apply_symm_apply y) }
  exact Nat.card_congr ec

lemma not_spScEquivSpAd_of_char_ne_two {k : Type*} [Field k] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hchar : ringChar k ≠ 2) :
    ¬ Nonempty (Sp_sc k ℓ ≃* Sp_ad k ℓ) := by
  rintro ⟨e⟩
  have hcard := center_card_eq_of_mulEquiv e
  rw [center_Sp_sc hℓ, center_Sp_ad hℓ] at hcard
  have h2ne : (2 : k) ≠ 0 := by
    intro h2
    have hdiv := (ringChar.spec k 2).mp (by simpa using h2)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h1 | h2'
    · exact absurd h1 (CharP.ringChar_ne_one)
    · exact hchar h2'
  have hneg_ne : (-1 : k) ≠ 1 := by
    intro h
    have : (2 : k) = 0 := by
      calc (2 : k) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [h]
        _ = 0 := sub_self 1
    exact h2ne this
  let z : Sp_sc k ℓ := ⟨⟨(-1 : k) • 1, by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, pow_mul]; norm_num⟩,
    neg_one_mem_Sp_sc k ℓ⟩
  have hz_mem : z ∈ (Z_d k (2 * ℓ) 2).subgroupOf (Sp_sc k ℓ) := by
    rw [Subgroup.mem_subgroupOf, mem_Z_d_iff (by omega : 0 < 2)]
    exact ⟨-1, by norm_num, rfl⟩
  have hz_ne : z ≠ 1 := by
    intro h
    have hval : (-1 : k) • (1 : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) k) = (1 : k) • 1 := by
      simpa [z] using congrArg (fun x : Sp_sc k ℓ => x.val.val) h
    exact hneg_ne (smul_one_inj (by omega) hval)
  have hbot_card : Nat.card (⊥ : Subgroup (Sp_ad k ℓ)) = 1 := Nat.card_unique
  rw [hbot_card] at hcard
  have : Finite ((Z_d k (2 * ℓ) 2).subgroupOf (Sp_sc k ℓ)) :=
    Nat.finite_of_card_ne_zero (by omega)
  have hsub : Subsingleton ((Z_d k (2 * ℓ) 2).subgroupOf (Sp_sc k ℓ)) :=
    (Nat.card_eq_one_iff_unique.mp hcard).1
  have := hsub.elim ⟨z, hz_mem⟩ ⟨1, one_mem _⟩
  exact hz_ne (congrArg Subtype.val this)

-- Perfectness of Sp_sc and Sp_ad when 2 ≠ 0 and 3 ≠ 0 in k
lemma hom_Sp_sc_commGroup_eq_one {k : Type*} [Field k] {ℓ : ℕ} {A : Type*} [CommGroup A]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (φ : Sp_sc k ℓ →* A) (x : Sp_sc k ℓ) :
    φ x = 1 := by
  have hcomm_triv : ∀ u v : Sp_sc k ℓ, φ (u * v * u⁻¹ * v⁻¹) = 1 := by
    intro u v
    simp only [map_mul, map_inv]
    rw [mul_comm (φ u) (φ v), mul_assoc (φ v), mul_inv_cancel, mul_one, mul_inv_cancel]
  have hTU : ∀ (a : Fin ℓ) (t : k),
      φ ⟨T_U a t, Ep_std_le_Sp_sc k ℓ (T_U_mem_Ep_std a t)⟩ = 1 := by
    intro a t
    let u : Sp_sc k ℓ := ⟨D_op a 2, Ep_std_le_Sp_sc k ℓ (D_op_mem_Ep_std a 2)⟩
    let v : Sp_sc k ℓ := ⟨T_U a (t / 3), Ep_std_le_Sp_sc k ℓ (T_U_mem_Ep_std a (t / 3))⟩
    have heq : u * v * u⁻¹ * v⁻¹ = ⟨T_U a t, Ep_std_le_Sp_sc k ℓ (T_U_mem_Ep_std a t)⟩ := by
      have hdir : (T_U a t).val * ((T_U a (t / 3)).val * (D_op a 2).val) =
          (D_op a 2).val * (T_U a (t / 3)).val := by
        rw [D_op_val a h2]
        change (1 + t • elemMat k (lo a) (hi a)) *
            ((1 + (t / 3) • elemMat k (lo a) (hi a)) *
              (1 + ((2 : k) - 1) • elemMat k (lo a) (lo a) +
                ((2 : k)⁻¹ - 1) • elemMat k (hi a) (hi a))) =
          (1 + ((2 : k) - 1) • elemMat k (lo a) (lo a) +
            ((2 : k)⁻¹ - 1) • elemMat k (hi a) (hi a)) *
            (1 + (t / 3) • elemMat k (lo a) (hi a))
        simp only [mul_add, add_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
          elemMat_mul_elemMat_of_eq, elemMat_mul_elemMat_of_ne (hi_ne_lo a a),
          smul_zero, add_zero, smul_smul]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [h2, h3]; ring
      have hvu : (u * v * u⁻¹ * v⁻¹) * (v * u) =
          (⟨T_U a t, Ep_std_le_Sp_sc k ℓ (T_U_mem_Ep_std a t)⟩ : Sp_sc k ℓ) * (v * u) := by
        have h1 : (u * v * u⁻¹ * v⁻¹) * (v * u) = u * v := by group
        rw [h1]
        apply Subtype.ext; apply Subtype.ext
        exact hdir.symm
      exact mul_right_cancel hvu
    rw [← heq]; exact hcomm_triv u v
  have hTL : ∀ (a : Fin ℓ) (t : k),
      φ ⟨T_L a t, Ep_std_le_Sp_sc k ℓ (T_L_mem_Ep_std a t)⟩ = 1 := by
    intro a t
    let u : Sp_sc k ℓ := ⟨D_op a 2⁻¹, Ep_std_le_Sp_sc k ℓ (D_op_mem_Ep_std a 2⁻¹)⟩
    let v : Sp_sc k ℓ := ⟨T_L a (t / 3), Ep_std_le_Sp_sc k ℓ (T_L_mem_Ep_std a (t / 3))⟩
    have heq : u * v * u⁻¹ * v⁻¹ = ⟨T_L a t, Ep_std_le_Sp_sc k ℓ (T_L_mem_Ep_std a t)⟩ := by
      have hdir : (T_L a t).val * ((T_L a (t / 3)).val * (D_op a 2⁻¹).val) =
          (D_op a 2⁻¹).val * (T_L a (t / 3)).val := by
        rw [D_op_val a (inv_ne_zero h2), inv_inv]
        change (1 + t • elemMat k (hi a) (lo a)) *
            ((1 + (t / 3) • elemMat k (hi a) (lo a)) *
              (1 + ((2 : k)⁻¹ - 1) • elemMat k (lo a) (lo a) +
                ((2 : k) - 1) • elemMat k (hi a) (hi a))) =
          (1 + ((2 : k)⁻¹ - 1) • elemMat k (lo a) (lo a) +
            ((2 : k) - 1) • elemMat k (hi a) (hi a)) *
            (1 + (t / 3) • elemMat k (hi a) (lo a))
        simp only [mul_add, add_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
          elemMat_mul_elemMat_of_eq, elemMat_mul_elemMat_of_ne (lo_ne_hi a a),
          smul_zero, add_zero, smul_smul]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [h2, h3]; ring
      have hvu : (u * v * u⁻¹ * v⁻¹) * (v * u) =
          (⟨T_L a t, Ep_std_le_Sp_sc k ℓ (T_L_mem_Ep_std a t)⟩ : Sp_sc k ℓ) * (v * u) := by
        have h1 : (u * v * u⁻¹ * v⁻¹) * (v * u) = u * v := by group
        rw [h1]
        apply Subtype.ext; apply Subtype.ext
        exact hdir.symm
      exact mul_right_cancel hvu
    rw [← heq]; exact hcomm_triv u v
  have hTD : ∀ {a b : Fin ℓ} (hab : a ≠ b) (t : k),
      φ ⟨T_D hab t, Ep_std_le_Sp_sc k ℓ (T_D_mem_Ep_std hab t)⟩ = 1 := by
    intro a b hab t
    let u : Sp_sc k ℓ := ⟨D_op a 2, Ep_std_le_Sp_sc k ℓ (D_op_mem_Ep_std a 2)⟩
    set v : Sp_sc k ℓ := ⟨T_D hab t, Ep_std_le_Sp_sc k ℓ (T_D_mem_Ep_std hab t)⟩
    have heq : u * v * u⁻¹ * v⁻¹ = v := by
      have hdir : (T_D hab t).val * ((T_D hab t).val * (D_op a 2).val) =
          (D_op a 2).val * (T_D hab t).val := by
        rw [D_op_val a h2]
        change (1 + t • elemMat k (lo a) (lo b) + (-t) • elemMat k (hi b) (hi a)) *
            ((1 + t • elemMat k (lo a) (lo b) + (-t) • elemMat k (hi b) (hi a)) *
              (1 + ((2 : k) - 1) • elemMat k (lo a) (lo a) +
                ((2 : k)⁻¹ - 1) • elemMat k (hi a) (hi a))) =
          (1 + ((2 : k) - 1) • elemMat k (lo a) (lo a) +
            ((2 : k)⁻¹ - 1) • elemMat k (hi a) (hi a)) *
            (1 + t • elemMat k (lo a) (lo b) + (-t) • elemMat k (hi b) (hi a))
        have hlo_ba : lo b ≠ lo a := fun h => hab.symm (lo_inj h)
        have hhi_ab : hi a ≠ hi b := fun h => hab (hi_inj h)
        simp only [mul_add, add_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
          elemMat_mul_elemMat_of_eq, elemMat_mul_elemMat_of_ne (hi_ne_lo a a),
          elemMat_mul_elemMat_of_ne (lo_ne_hi a b), elemMat_mul_elemMat_of_ne (lo_ne_hi b a),
          elemMat_mul_elemMat_of_ne (lo_ne_hi b b), elemMat_mul_elemMat_of_ne hlo_ba,
          elemMat_mul_elemMat_of_ne hhi_ab, smul_zero, add_zero, smul_smul]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [h2]; ring
      have hvu : (u * v * u⁻¹ * v⁻¹) * (v * u) = v * (v * u) := by
        have h1 : (u * v * u⁻¹ * v⁻¹) * (v * u) = u * v := by group
        rw [h1]
        apply Subtype.ext; apply Subtype.ext
        exact hdir.symm
      exact mul_right_cancel hvu
    rw [← heq]; exact hcomm_triv u v
  have hTS : ∀ {a b : Fin ℓ} (hab : a ≠ b) (t : k),
      φ ⟨T_S hab t, Ep_std_le_Sp_sc k ℓ (T_S_mem_Ep_std hab t)⟩ = 1 := by
    intro a b hab t
    let u : Sp_sc k ℓ := ⟨D_op a 2, Ep_std_le_Sp_sc k ℓ (D_op_mem_Ep_std a 2)⟩
    set v : Sp_sc k ℓ := ⟨T_S hab t, Ep_std_le_Sp_sc k ℓ (T_S_mem_Ep_std hab t)⟩
    have heq : u * v * u⁻¹ * v⁻¹ = v := by
      have hdir : (T_S hab t).val * ((T_S hab t).val * (D_op a 2).val) =
          (D_op a 2).val * (T_S hab t).val := by
        rw [D_op_val a h2]
        change (1 + t • elemMat k (lo a) (hi b) + t • elemMat k (lo b) (hi a)) *
            ((1 + t • elemMat k (lo a) (hi b) + t • elemMat k (lo b) (hi a)) *
              (1 + ((2 : k) - 1) • elemMat k (lo a) (lo a) +
                ((2 : k)⁻¹ - 1) • elemMat k (hi a) (hi a))) =
          (1 + ((2 : k) - 1) • elemMat k (lo a) (lo a) +
            ((2 : k)⁻¹ - 1) • elemMat k (hi a) (hi a)) *
            (1 + t • elemMat k (lo a) (hi b) + t • elemMat k (lo b) (hi a))
        have hlo_ab : lo a ≠ lo b := fun h => hab (lo_inj h)
        have hhi_ba : hi b ≠ hi a := fun h => hab.symm (hi_inj h)
        simp only [mul_add, add_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
          elemMat_mul_elemMat_of_eq, elemMat_mul_elemMat_of_ne (hi_ne_lo a a),
          elemMat_mul_elemMat_of_ne (hi_ne_lo b a), elemMat_mul_elemMat_of_ne (hi_ne_lo b b),
          elemMat_mul_elemMat_of_ne (hi_ne_lo a b), elemMat_mul_elemMat_of_ne hlo_ab,
          elemMat_mul_elemMat_of_ne hhi_ba, smul_zero, add_zero, smul_smul]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [h2]; ring
      have hvu : (u * v * u⁻¹ * v⁻¹) * (v * u) = v * (v * u) := by
        have h1 : (u * v * u⁻¹ * v⁻¹) * (v * u) = u * v := by group
        rw [h1]
        apply Subtype.ext; apply Subtype.ext
        exact hdir.symm
      exact mul_right_cancel hvu
    rw [← heq]; exact hcomm_triv u v
  have hTB : ∀ {a b : Fin ℓ} (hab : a ≠ b) (t : k),
      φ ⟨T_B hab t, Ep_std_le_Sp_sc k ℓ (T_B_mem_Ep_std hab t)⟩ = 1 := by
    intro a b hab t
    let u : Sp_sc k ℓ := ⟨D_op a 2⁻¹, Ep_std_le_Sp_sc k ℓ (D_op_mem_Ep_std a 2⁻¹)⟩
    set v : Sp_sc k ℓ := ⟨T_B hab t, Ep_std_le_Sp_sc k ℓ (T_B_mem_Ep_std hab t)⟩
    have heq : u * v * u⁻¹ * v⁻¹ = v := by
      have hdir : (T_B hab t).val * ((T_B hab t).val * (D_op a 2⁻¹).val) =
          (D_op a 2⁻¹).val * (T_B hab t).val := by
        rw [D_op_val a (inv_ne_zero h2), inv_inv]
        change (1 + t • elemMat k (hi a) (lo b) + t • elemMat k (hi b) (lo a)) *
            ((1 + t • elemMat k (hi a) (lo b) + t • elemMat k (hi b) (lo a)) *
              (1 + ((2 : k)⁻¹ - 1) • elemMat k (lo a) (lo a) +
                ((2 : k) - 1) • elemMat k (hi a) (hi a))) =
          (1 + ((2 : k)⁻¹ - 1) • elemMat k (lo a) (lo a) +
            ((2 : k) - 1) • elemMat k (hi a) (hi a)) *
            (1 + t • elemMat k (hi a) (lo b) + t • elemMat k (hi b) (lo a))
        have hlo_ba : lo b ≠ lo a := fun h => hab.symm (lo_inj h)
        have hhi_ab : hi a ≠ hi b := fun h => hab (hi_inj h)
        simp only [mul_add, add_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
          elemMat_mul_elemMat_of_eq, elemMat_mul_elemMat_of_ne (lo_ne_hi a a),
          elemMat_mul_elemMat_of_ne (lo_ne_hi b a), elemMat_mul_elemMat_of_ne (lo_ne_hi b b),
          elemMat_mul_elemMat_of_ne (lo_ne_hi a b), elemMat_mul_elemMat_of_ne hlo_ba,
          elemMat_mul_elemMat_of_ne hhi_ab, smul_zero, add_zero, smul_smul]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [h2]; ring
      have hvu : (u * v * u⁻¹ * v⁻¹) * (v * u) = v * (v * u) := by
        have h1 : (u * v * u⁻¹ * v⁻¹) * (v * u) = u * v := by group
        rw [h1]
        apply Subtype.ext; apply Subtype.ext
        exact hdir.symm
      exact mul_right_cancel hvu
    rw [← heq]; exact hcomm_triv u v
  have hgen : ∀ (g : SL k (2 * ℓ)) (hg : g ∈ TwistedRootGen k (2 * ℓ) (RingEquiv.refl k)),
      φ ⟨conjP k ℓ g, (conjP_mem_Sp_sc_iff k ℓ g).mpr
        (twistedRootGen_subset_fullFixedSL (fun _ => rfl) hg)⟩ = 1 := by
    intro g hg
    have hmem_sp : conjP k ℓ g ∈ Sp_sc k ℓ :=
      (conjP_mem_Sp_sc_iff k ℓ g).mpr (twistedRootGen_subset_fullFixedSL (fun _ => rfl) hg)
    rcases hg with
      ⟨i, j, t, hij, hijm, _, hgv⟩ |
      ⟨i, j, i', j', t, hij, hijm, _, _, hi'j, hj'i, hgv⟩ |
      ⟨i, k0, _, _, _, hk2, _, _, _, _⟩
    · -- Type I: i + j + 1 = 2*ℓ, so one is lo a and one is rev a
      by_cases hi1 : i.val < ℓ
      · let a : Fin ℓ := ⟨i.val, hi1⟩
        have hia : i = lo a := Fin.ext rfl
        have hja : j = rev a := Fin.ext (by dsimp [rev, a]; omega)
        have heq : (⟨conjP k ℓ g, hmem_sp⟩ : Sp_sc k ℓ) =
            ⟨T_U a (t * (-1 : k) ^ a.val), Ep_std_le_Sp_sc k ℓ (T_U_mem_Ep_std a _)⟩ := by
          apply Subtype.ext; apply Subtype.ext
          change (P_mat k ℓ)ᵀ * g.val * P_mat k ℓ =
            1 + (t * (-1 : k) ^ a.val) • elemMat k (lo a) (hi a)
          rw [hgv, hia, hja]
          simp [mul_add, add_mul,
            P_mat_transpose_mul, P_mat_conj_elemMat_lo_rev, smul_smul]
        rw [heq]; exact hTU a _
      · let a : Fin ℓ := ⟨j.val, by omega⟩
        have hja : j = lo a := Fin.ext rfl
        have hia : i = rev a := Fin.ext (by dsimp [rev, a]; omega)
        have heq : (⟨conjP k ℓ g, hmem_sp⟩ : Sp_sc k ℓ) =
            ⟨T_L a (t * (-1 : k) ^ a.val), Ep_std_le_Sp_sc k ℓ (T_L_mem_Ep_std a _)⟩ := by
          apply Subtype.ext; apply Subtype.ext
          change (P_mat k ℓ)ᵀ * g.val * P_mat k ℓ =
            1 + (t * (-1 : k) ^ a.val) • elemMat k (hi a) (lo a)
          rw [hgv, hia, hja]
          simp [mul_add, add_mul,
            P_mat_transpose_mul, P_mat_conj_elemMat_rev_lo, smul_smul]
        rw [heq]; exact hTL a _
    · -- Type IIa: 4 subcases depending on i < ℓ and j < ℓ
      by_cases hi1 : i.val < ℓ <;> by_cases hj1 : j.val < ℓ
      · let a : Fin ℓ := ⟨i.val, hi1⟩
        let b : Fin ℓ := ⟨j.val, hj1⟩
        have hab : a ≠ b := fun h =>
          hij (Fin.ext (by have := congrArg Fin.val h; dsimp [a, b] at this; exact this))
        have hia : i = lo a := Fin.ext rfl
        have hjb : j = lo b := Fin.ext rfl
        have hi'b : i' = rev b := Fin.ext (by dsimp [rev, b]; omega)
        have hj'a : j' = rev a := Fin.ext (by dsimp [rev, a]; omega)
        have heq : (⟨conjP k ℓ g, hmem_sp⟩ : Sp_sc k ℓ) =
            ⟨T_D hab t, Ep_std_le_Sp_sc k ℓ (T_D_mem_Ep_std hab t)⟩ := by
          apply Subtype.ext; apply Subtype.ext
          change (P_mat k ℓ)ᵀ * g.val * P_mat k ℓ = (T_D hab t).val
          rw [hgv, hia, hjb, hi'b, hj'a]
          simp only [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
            P_mat_transpose_mul, P_mat_conj_elemMat_lo_lo, P_mat_conj_elemMat_rev_rev, smul_smul,
            RingEquiv.refl_apply, T_D]
          have hc :
              (-1 : k) ^ ((lo a).val + (lo b).val + 1) * t * (-1 : k) ^ (b.val + a.val) = -t := by
            have hp :
                (-1 : k) ^ ((lo a).val + (lo b).val + 1) * (-1 : k) ^ (b.val + a.val) = -1 := by
              rw [← pow_add]
              have : (lo a).val + (lo b).val + 1 + (b.val + a.val) = 2 * (a.val + b.val) + 1 := by
                dsimp [lo]; omega
              rw [this, pow_succ, pow_mul]; norm_num
            calc (-1 : k) ^ ((lo a).val + (lo b).val + 1) * t * (-1 : k) ^ (b.val + a.val)
                = ((-1 : k) ^ ((lo a).val + (lo b).val + 1) *
                    (-1 : k) ^ (b.val + a.val)) * t := by ring
              _ = -t := by rw [hp]; ring
          rw [hc]
        rw [heq]; exact hTD hab t
      · let a : Fin ℓ := ⟨i.val, hi1⟩
        let b : Fin ℓ := ⟨2 * ℓ - 1 - j.val, by omega⟩
        have hab : a ≠ b := fun h =>
          hijm (by have := congrArg Fin.val h; dsimp [a, b] at this; omega)
        have hia : i = lo a := Fin.ext rfl
        have hjb : j = rev b := Fin.ext (by dsimp [rev, b]; omega)
        have hi'b : i' = lo b := Fin.ext (by dsimp [lo, b]; omega)
        have hj'a : j' = rev a := Fin.ext (by dsimp [rev, a]; omega)
        have heq : (⟨conjP k ℓ g, hmem_sp⟩ : Sp_sc k ℓ) =
            ⟨T_S hab (t * (-1 : k) ^ b.val), Ep_std_le_Sp_sc k ℓ (T_S_mem_Ep_std hab _)⟩ := by
          apply Subtype.ext; apply Subtype.ext
          change (P_mat k ℓ)ᵀ * g.val * P_mat k ℓ = (T_S hab (t * (-1 : k) ^ b.val)).val
          rw [hgv, hia, hjb, hi'b, hj'a]
          simp only [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
            P_mat_transpose_mul, P_mat_conj_elemMat_lo_rev, smul_smul, RingEquiv.refl_apply, T_S]
          have hc : (-1 : k) ^ ((lo a).val + (rev b).val + 1) * t * (-1 : k) ^ a.val =
              t * (-1 : k) ^ b.val := by
            have hp : (-1 : k) ^ ((lo a).val + (rev b).val + 1) * (-1 : k) ^ a.val =
                (-1 : k) ^ b.val := by
              rw [← pow_add]
              exact neg_one_pow_eq_of_even_sum ⟨ℓ + a.val, by dsimp [lo, rev]; omega⟩
            calc (-1 : k) ^ ((lo a).val + (rev b).val + 1) * t * (-1 : k) ^ a.val
                = t * ((-1 : k) ^ ((lo a).val + (rev b).val + 1) * (-1 : k) ^ a.val) := by ring
              _ = t * (-1 : k) ^ b.val := by rw [hp]
          rw [hc]
        rw [heq]; exact hTS hab _
      · let a : Fin ℓ := ⟨2 * ℓ - 1 - i.val, by omega⟩
        let b : Fin ℓ := ⟨j.val, hj1⟩
        have hab : a ≠ b := fun h =>
          hijm (by have := congrArg Fin.val h; dsimp [a, b] at this; omega)
        have hia : i = rev a := Fin.ext (by dsimp [rev, a]; omega)
        have hjb : j = lo b := Fin.ext rfl
        have hi'b : i' = rev b := Fin.ext (by dsimp [rev, b]; omega)
        have hj'a : j' = lo a := Fin.ext (by dsimp [lo, a]; omega)
        have heq : (⟨conjP k ℓ g, hmem_sp⟩ : Sp_sc k ℓ) =
            ⟨T_B hab (t * (-1 : k) ^ a.val), Ep_std_le_Sp_sc k ℓ (T_B_mem_Ep_std hab _)⟩ := by
          apply Subtype.ext; apply Subtype.ext
          change (P_mat k ℓ)ᵀ * g.val * P_mat k ℓ = (T_B hab (t * (-1 : k) ^ a.val)).val
          rw [hgv, hia, hjb, hi'b, hj'a]
          simp only [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
            P_mat_transpose_mul, P_mat_conj_elemMat_rev_lo, smul_smul, RingEquiv.refl_apply, T_B]
          have hc : (-1 : k) ^ ((rev a).val + (lo b).val + 1) * t * (-1 : k) ^ b.val =
              t * (-1 : k) ^ a.val := by
            have hp : (-1 : k) ^ ((rev a).val + (lo b).val + 1) * (-1 : k) ^ b.val =
                (-1 : k) ^ a.val := by
              rw [← pow_add]
              exact neg_one_pow_eq_of_even_sum ⟨ℓ + b.val, by dsimp [lo, rev]; omega⟩
            calc (-1 : k) ^ ((rev a).val + (lo b).val + 1) * t * (-1 : k) ^ b.val
                = t * ((-1 : k) ^ ((rev a).val + (lo b).val + 1) * (-1 : k) ^ b.val) := by ring
              _ = t * (-1 : k) ^ a.val := by rw [hp]
          rw [hc]
        rw [heq]; exact hTB hab _
      · let a : Fin ℓ := ⟨2 * ℓ - 1 - j.val, by omega⟩
        let b : Fin ℓ := ⟨2 * ℓ - 1 - i.val, by omega⟩
        have hab : a ≠ b := fun h =>
          hij (by ext; have := congrArg Fin.val h; dsimp [a, b] at this; omega)
        have hia : i = rev b := Fin.ext (by dsimp [rev, b]; omega)
        have hjb : j = rev a := Fin.ext (by dsimp [rev, a]; omega)
        have hi'a : i' = lo a := Fin.ext (by dsimp [lo, a]; omega)
        have hj'b : j' = lo b := Fin.ext (by dsimp [lo, b]; omega)
        let s : k := (-1 : k) ^ ((rev b).val + (rev a).val + 1) * t
        have heq : (⟨conjP k ℓ g, hmem_sp⟩ : Sp_sc k ℓ) =
            ⟨T_D hab s, Ep_std_le_Sp_sc k ℓ (T_D_mem_Ep_std hab s)⟩ := by
          apply Subtype.ext; apply Subtype.ext
          change (P_mat k ℓ)ᵀ * g.val * P_mat k ℓ = (T_D hab s).val
          rw [hgv, hia, hjb, hi'a, hj'b]
          simp only [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
            P_mat_transpose_mul, P_mat_conj_elemMat_lo_lo, P_mat_conj_elemMat_rev_rev, smul_smul,
            RingEquiv.refl_apply, T_D, s]
          have hc : t * (-1 : k) ^ (b.val + a.val) =
              -((-1 : k) ^ ((rev b).val + (rev a).val + 1) * t) := by
            have hp : (-1 : k) ^ ((rev b).val + (rev a).val + 1) + (-1 : k) ^ (b.val + a.val) = 0 :=
              neg_one_pow_add_odd ⟨2 * ℓ - 1, by dsimp [rev]; omega⟩
            have hp' : (-1 : k) ^ (b.val + a.val) = -(-1 : k) ^ ((rev b).val + (rev a).val + 1) :=
              eq_neg_of_add_eq_zero_right hp
            rw [hp']; ring
          rw [hc]; abel
        rw [heq]; exact hTD hab s
    · omega
  -- Lift from TwistedRootGen to all of Sp_sc k ℓ via Ep_std_eq_Sp_sc
  have hx : x.val ∈ Ep_std k ℓ := by rw [Ep_std_eq_Sp_sc]; exact x.prop
  rcases hx with ⟨g, hg, hgx⟩
  let K : Subgroup (SL k (2 * ℓ)) :=
    { carrier := {y | ∃ hy : conjP k ℓ y ∈ Sp_sc k ℓ, φ ⟨conjP k ℓ y, hy⟩ = 1}
      one_mem' := ⟨by rw [map_one]; exact one_mem _, by
        have : (⟨conjP k ℓ 1, by rw [map_one]; exact one_mem _⟩ : Sp_sc k ℓ) = 1 := by
          apply Subtype.ext; simp
        rw [this, map_one]⟩
      mul_mem' := by
        rintro u v ⟨hu, hφu⟩ ⟨hv, hφv⟩
        refine ⟨by rw [map_mul]; exact mul_mem hu hv, ?_⟩
        have : (⟨conjP k ℓ (u * v), by rw [map_mul]; exact mul_mem hu hv⟩ : Sp_sc k ℓ) =
            ⟨conjP k ℓ u, hu⟩ * ⟨conjP k ℓ v, hv⟩ := by apply Subtype.ext; simp
        rw [this, map_mul, hφu, hφv, mul_one]
      inv_mem' := by
        rintro u ⟨hu, hφu⟩
        refine ⟨by rw [map_inv]; exact inv_mem hu, ?_⟩
        have : (⟨conjP k ℓ u⁻¹, by rw [map_inv]; exact inv_mem hu⟩ : Sp_sc k ℓ) =
            (⟨conjP k ℓ u, hu⟩ : Sp_sc k ℓ)⁻¹ := by apply Subtype.ext; simp
        rw [this, map_inv, hφu, inv_one] }
  have hle : ElemTwistedSL k (2 * ℓ) (RingEquiv.refl k) ≤ K :=
    (Subgroup.closure_le K).mpr (fun y hy => ⟨_, hgen y hy⟩)
  obtain ⟨hy, hφy⟩ := hle hg
  have hxeq : x = ⟨conjP k ℓ g, hy⟩ := Subtype.ext hgx.symm
  rw [hxeq]; exact hφy

lemma hom_Sp_ad_commGroup_eq_one {k : Type*} [Field k] {ℓ : ℕ} {A : Type*} [CommGroup A]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (ψ : Sp_ad k ℓ →* A) (q : Sp_ad k ℓ) :
    ψ q = 1 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  exact hom_Sp_sc_commGroup_eq_one h2 h3
    (ψ.comp (QuotientGroup.mk' ((Z_d k (2 * ℓ) 2).subgroupOf (Sp_sc k ℓ)))) x

-- -----------------------------------------------------------------------------
-- Section 5: Parts 1, 2, and 3 (ℂ 3-way split, ℝ similitude obstruction, rings)
-- -----------------------------------------------------------------------------

lemma complex_fullFixed_pow_ell {ℓ d : ℕ} (_hℓ : 0 < ℓ) (hd : 0 < d) {g : SL ℂ (2 * ℓ)} {u : ℂ}
    (hu : u ^ d = 1) (hg : g.valᵀ * J_mat ℂ (2 * ℓ) * g.val = u • J_mat ℂ (2 * ℓ)) :
    u ^ ℓ = 1 := by
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, zero_pow (Nat.ne_of_gt hd)] at hu; exact zero_ne_one hu
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq u (by norm_num : 0 < 2)
  have hw_ne : w ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at hw; exact hu_ne hw.symm
  let M : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) ℂ := w⁻¹ • g.val
  have hM : Mᵀ * J_mat ℂ (2 * ℓ) * M = J_mat ℂ (2 * ℓ) := by
    dsimp [M]
    simp only [Matrix.smul_mul, Matrix.mul_smul, hg, smul_smul]
    have h1 : w⁻¹ * (w⁻¹ * u) = 1 := by
      rw [← hw, sq]; field_simp [hw_ne]
    rw [h1, one_smul]
  have hdet : M.det = 1 := J_mat_symplectic_det_eq_one M hM
  dsimp [M] at hdet
  rw [Matrix.det_smul, Fintype.card_fin, g.prop, mul_one, pow_mul, inv_pow, hw] at hdet
  have hinv : (u ^ ℓ)⁻¹ = 1 := by simpa [inv_pow] using hdet
  exact inv_eq_one.mp hinv

lemma complex_fullFixedQuot_eq_imTwistedQuot_of_half_pow {ℓ d : ℕ} (_hℓ : 0 < ℓ) (hd : 0 < d)
    (hddiv : d ∣ 2 * ℓ) {q : G_A ℂ (2 * ℓ) d} {g : SL ℂ (2 * ℓ)} (hgq : QuotientGroup.mk g = q)
    {u : ℂ} (_hu : u ^ d = 1) (hg : g.valᵀ * J_mat ℂ (2 * ℓ) * g.val = u • J_mat ℂ (2 * ℓ))
    (hw_ex : ∃ w : ℂ, w ^ 2 = u ∧ w ^ d = 1) :
    q ∈ ImTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d := by
  obtain ⟨w, hw2, hwd⟩ := hw_ex
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, zero_pow (Nat.ne_of_gt hd)] at hwd; exact zero_ne_one hwd
  obtain ⟨t, ht⟩ := hddiv
  have hw2l : w ^ (2 * ℓ) = 1 := by rw [ht, pow_mul, hwd, one_pow]
  let M : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) ℂ := w⁻¹ • g.val
  have hM : Mᵀ * J_mat ℂ (2 * ℓ) * M = J_mat ℂ (2 * ℓ) := by
    dsimp [M]
    simp only [Matrix.smul_mul, Matrix.mul_smul, hg, smul_smul]
    have h1 : w⁻¹ * (w⁻¹ * u) = 1 := by rw [← hw2, sq]; field_simp [hw_ne]
    rw [h1, one_smul]
  have hMdet : M.det = 1 := J_mat_symplectic_det_eq_one M hM
  let m : SL ℂ (2 * ℓ) := ⟨M, hMdet⟩
  have hm : m ∈ FullFixedSL ℂ (2 * ℓ) (RingEquiv.refl ℂ) := by
    rw [mem_FullFixedSL_iff]
    have hmap : m.val.map (RingEquiv.refl ℂ) = m.val := by ext i j; rfl
    rw [hmap]; exact hM
  let z : SL ℂ (2 * ℓ) := ⟨w • 1, by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, hw2l]⟩
  have hz : z ∈ Z_d ℂ (2 * ℓ) d := (mem_Z_d_iff hd z).mpr ⟨w, hwd, rfl⟩
  have hgm : g = z * m := by
    apply Subtype.ext
    change g.val = (w • (1 : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) ℂ)) * (w⁻¹ • g.val)
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ hw_ne, one_smul]
  refine ⟨m, hm, ?_⟩
  change QuotientGroup.mk m = q
  rw [← hgq, hgm, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff z).mpr hz, one_mul]

lemma complex_fullFixedQuot_eq_imTwistedQuot_odd {ℓ d : ℕ} (hℓ : 0 < ℓ) (hd : 0 < d)
    (hddiv : d ∣ 2 * ℓ) (hodd : Odd d) :
    FullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d =
      ImTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d := by
  apply le_antisymm _ (imTwistedQuot_le_fullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d)
  intro q hq
  obtain ⟨g, rfl, u, hu, hg⟩ := (mem_FullFixedQuot_iff hd q).mp hq
  have hmap : g.val.map (RingEquiv.refl ℂ) = g.val := by ext i j; rfl
  rw [hmap] at hg
  obtain ⟨k, hk⟩ := hodd
  apply complex_fullFixedQuot_eq_imTwistedQuot_of_half_pow hℓ hd hddiv rfl hu hg
  refine ⟨u ^ (k + 1), ?_, ?_⟩
  · rw [← pow_mul]
    have : (k + 1) * 2 = d + 1 := by omega
    rw [this, pow_succ, hu, one_mul]
  · rw [← pow_mul, mul_comm, pow_mul, hu, one_pow]

lemma complex_fullFixedQuot_eq_imTwistedQuot_even_odd {ℓ d : ℕ} (hℓ : 0 < ℓ) (hd : 0 < d)
    (hddiv : d ∣ 2 * ℓ) (heven : Even d) (hodd_q : Odd (2 * ℓ / d)) :
    FullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d =
      ImTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d := by
  apply le_antisymm _ (imTwistedQuot_le_fullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d)
  intro q hq
  obtain ⟨g, rfl, u, hu, hg⟩ := (mem_FullFixedQuot_iff hd q).mp hq
  have hmap : g.val.map (RingEquiv.refl ℂ) = g.val := by ext i j; rfl
  rw [hmap] at hg
  have hul : u ^ ℓ = 1 := complex_fullFixed_pow_ell hℓ hd hu hg
  obtain ⟨k, hk⟩ := heven
  obtain ⟨r, hr⟩ := hodd_q
  have h2l : 2 * ℓ = d * (2 * ℓ / d) := (Nat.mul_div_cancel' hddiv).symm
  have hlk : ℓ = k * (2 * r + 1) := by rw [hr, hk] at h2l; linarith
  have huk2 : (u ^ k) ^ 2 = 1 := by rw [← pow_mul, show k * 2 = d by omega, hu]
  have huk : u ^ k = 1 := by
    have h1 : (u ^ k) ^ (2 * r + 1) = 1 := by rw [← pow_mul, ← hlk, hul]
    rw [pow_succ, pow_mul, huk2, one_pow, one_mul] at h1
    exact h1
  apply complex_fullFixedQuot_eq_imTwistedQuot_of_half_pow hℓ hd hddiv rfl hu hg
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq u (by norm_num : 0 < 2)
  refine ⟨w, hw, ?_⟩
  rw [show d = 2 * k by omega, pow_mul, hw, huk]

/-- The 3rd branch of Part 2 over `ℂ`: when `Even d` and `Even (2*ℓ/d)`,
`FullFixedQuot ℂ (2*ℓ) .refl d ≃* Sp_ad ℂ ℓ × Multiplicative (ZMod 2)`. -/
noncomputable def complexFullFixedQuotEquivProd {ℓ d : ℕ} (hℓ : 2 ≤ ℓ) (hd : 0 < d)
    (hddiv : d ∣ 2 * ℓ) (heven : Even d) (heven_q : Even (2 * ℓ / d)) :
    FullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d ≃*
      (Sp_ad ℂ ℓ × Multiplicative (ZMod 2)) := by
  let k := d / 2
  have hk : d = k + k := by obtain ⟨k0, hk0⟩ := heven; omega
  let s := (2 * ℓ / d) / 2
  have hs : 2 * ℓ / d = s + s := by obtain ⟨s0, hs0⟩ := heven_q; omega
  have h2l : 2 * ℓ = d * (2 * ℓ / d) := (Nat.mul_div_cancel' hddiv).symm
  have h2ls : 2 * ℓ = 2 * d * s := by rw [hs] at h2l; linarith
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  let ζ : ℂ := Complex.exp (Real.pi * Complex.I / (d : ℂ))
  have hζd : ζ ^ d = -1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hd_ne, Complex.exp_pi_mul_I]
  have hζ2d : ζ ^ (2 * d) = 1 := by rw [mul_comm, pow_mul, hζd]; norm_num
  have hζ2l : ζ ^ (2 * ℓ) = 1 := by rw [h2ls, pow_mul, hζ2d, one_pow]
  let g0 : SL ℂ (2 * ℓ) := ⟨ζ • 1, by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, hζ2l]⟩
  have hg0_sp : g0.valᵀ * J_mat ℂ (2 * ℓ) * g0.val = (ζ ^ 2) • J_mat ℂ (2 * ℓ) := by
    change (ζ • (1 : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) ℂ))ᵀ * J_mat ℂ (2 * ℓ) * (ζ • 1) = _
    simp [Matrix.transpose_smul, smul_smul, sq]
  have hq0_mem : (QuotientGroup.mk g0 : G_A ℂ (2 * ℓ) d) ∈
      FullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d := by
    rw [mem_FullFixedQuot_iff hd]
    refine ⟨g0, rfl, ζ ^ 2, by rw [← pow_mul, hζ2d], ?_⟩
    have hmap : g0.val.map (RingEquiv.refl ℂ) = g0.val := by ext i j; rfl
    rw [hmap]; exact hg0_sp
  let q0 : FullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d := ⟨QuotientGroup.mk g0, hq0_mem⟩
  have hq0_sq : q0 * q0 = 1 := by
    apply Subtype.ext
    change (QuotientGroup.mk g0 : G_A ℂ (2 * ℓ) d) * QuotientGroup.mk g0 = 1
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, mem_Z_d_iff hd]
    refine ⟨ζ ^ 2, by rw [← pow_mul, hζ2d], ?_⟩
    change g0.val * g0.val = (ζ ^ 2) • 1
    dsimp [g0]
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, sq]
  have hq0_comm : ∀ x : FullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d, q0 * x = x * q0 := by
    intro x
    obtain ⟨g, hgx⟩ := QuotientGroup.mk_surjective x.val
    apply Subtype.ext
    change (QuotientGroup.mk g0 : G_A ℂ (2 * ℓ) d) * x.val = x.val * QuotientGroup.mk g0
    rw [← hgx, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    congr 1
    apply Subtype.ext
    change g0.val * g.val = g.val * g0.val
    dsimp [g0]
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  -- Multiplier invariant u^k ∈ {1, -1} distinguishes ImTwistedQuot from q0 * ImTwistedQuot
  have hinv_uk : ∀ (g1 g2 : SL ℂ (2 * ℓ)) (u1 u2 : ℂ),
      QuotientGroup.mk g1 = (QuotientGroup.mk g2 : G_A ℂ (2 * ℓ) d) →
      g1.valᵀ * J_mat ℂ (2 * ℓ) * g1.val = u1 • J_mat ℂ (2 * ℓ) →
      g2.valᵀ * J_mat ℂ (2 * ℓ) * g2.val = u2 • J_mat ℂ (2 * ℓ) →
      u1 ^ k = u2 ^ k := by
    intro g1 g2 u1 u2 hq h1 h2
    have hmem : g2⁻¹ * g1 ∈ Z_d ℂ (2 * ℓ) d := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hq,
        inv_mul_cancel]
    obtain ⟨z, hzd, hz⟩ := (mem_Z_d_iff hd _).mp hmem
    have hg1 : g1.val = z • g2.val := by
      have : g1 = g2 * (g2⁻¹ * g1) := by group
      have hv := congrArg Subtype.val this
      rw [Matrix.SpecialLinearGroup.coe_mul, hz, Matrix.mul_smul, mul_one] at hv
      exact hv
    have hrel : (z ^ 2 * u2) • J_mat ℂ (2 * ℓ) = u1 • J_mat ℂ (2 * ℓ) := by
      rw [← h1, hg1, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        h2, smul_smul, smul_smul, sq, mul_assoc]
    have hu1 : u1 = z ^ 2 * u2 := (smul_J_mat_inj (by omega) hrel).symm
    rw [hu1, mul_pow, ← pow_mul, show 2 * k = d by omega, hzd, one_mul]
  have hq0_not_im : q0.val ∉ ImTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d := by
    rintro ⟨m, hm, hmq⟩
    have hm_sp : m.valᵀ * J_mat ℂ (2 * ℓ) * m.val = (1 : ℂ) • J_mat ℂ (2 * ℓ) := by
      rw [one_smul]
      have h := (mem_FullFixedSL_iff m).mp hm
      have hmap : m.val.map (RingEquiv.refl ℂ) = m.val := by ext i j; rfl
      rwa [hmap] at h
    have heq := hinv_uk m g0 1 (ζ ^ 2) hmq hm_sp hg0_sp
    rw [one_pow, ← pow_mul, show 2 * k = d by omega, hζd] at heq
    norm_num at heq
  -- Direct product map Φ : ImTwistedQuot × Multiplicative (ZMod 2) →* FullFixedQuot
  let ι : ImTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d →*
      FullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d :=
    Subgroup.inclusion (imTwistedQuot_le_fullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d)
  let σ : Multiplicative (ZMod 2) →* FullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d :=
    { toFun := fun y => if Multiplicative.toAdd y = (0 : ZMod 2) then 1 else q0
      map_one' := by simp
      map_mul' := fun y1 y2 => by
        change (if Multiplicative.toAdd y1 + Multiplicative.toAdd y2 = (0 : ZMod 2)
            then 1 else q0) =
          (if Multiplicative.toAdd y1 = 0 then 1 else q0) *
            (if Multiplicative.toAdd y2 = 0 then 1 else q0)
        generalize Multiplicative.toAdd y1 = a
        generalize Multiplicative.toAdd y2 = b
        have ha : a = 0 ∨ a = 1 := by
          fin_cases a
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hb : b = 0 ∨ b = 1 := by
          fin_cases b
          · exact Or.inl rfl
          · exact Or.inr rfl
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · simp
        · simp [h10]
        · simp [h10]
        · simp [h11, h10, hq0_sq] }
  let Φ : ImTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d × Multiplicative (ZMod 2) →*
      FullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d :=
    { toFun := fun p => ι p.1 * σ p.2
      map_one' := by simp
      map_mul' := fun p1 p2 => by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        have hcomm : σ p1.2 * ι p2.1 = ι p2.1 * σ p1.2 := by
          dsimp [σ]; split_ifs
          · rw [one_mul, mul_one]
          · exact hq0_comm (ι p2.1)
        calc ι p1.1 * ι p2.1 * (σ p1.2 * σ p2.2)
            = ι p1.1 * (ι p2.1 * σ p1.2) * σ p2.2 := by group
          _ = ι p1.1 * (σ p1.2 * ι p2.1) * σ p2.2 := by rw [← hcomm]
          _ = ι p1.1 * σ p1.2 * (ι p2.1 * σ p2.2) := by group }
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · -- Injective
      intro p1 p2 hp
      have h1 : ι (p2.1⁻¹ * p1.1) = σ (p2.2 * p1.2⁻¹) := by
        have hmul : ι p1.1 * σ p1.2 = ι p2.1 * σ p2.2 := hp
        rw [map_mul, map_inv, map_mul, map_inv]
        calc (ι p2.1)⁻¹ * ι p1.1 = (ι p2.1)⁻¹ * (ι p1.1 * σ p1.2) * (σ p1.2)⁻¹ := by group
          _ = (ι p2.1)⁻¹ * (ι p2.1 * σ p2.2) * (σ p1.2)⁻¹ := by rw [hmul]
          _ = σ p2.2 * (σ p1.2)⁻¹ := by group
      have hp2 : p1.2 = p2.2 := by
        by_contra hne
        have hne' : Multiplicative.toAdd (p2.2 * p1.2⁻¹) ≠ (0 : ZMod 2) := by
          intro h0
          have : p2.2 * p1.2⁻¹ = 1 := Multiplicative.toAdd.injective (by simpa using h0)
          exact hne (eq_of_mul_inv_eq_one this).symm
        have hσ : σ (p2.2 * p1.2⁻¹) = q0 := if_neg hne'
        rw [hσ] at h1
        exact hq0_not_im (h1 ▸ (p2.1⁻¹ * p1.1).prop)
      have hp1 : p1.1 = p2.1 := by
        rw [hp2, mul_inv_cancel, map_one] at h1
        have : p2.1⁻¹ * p1.1 = 1 := Subtype.ext
          (congrArg (fun z : FullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d => z.val) h1)
        exact (eq_of_inv_mul_eq_one this).symm
      exact Prod.ext hp1 hp2
    · -- Surjective
      intro x
      obtain ⟨g, hgx, u, hu, hg⟩ := (mem_FullFixedQuot_iff hd x.val).mp x.prop
      have hmap : g.val.map (RingEquiv.refl ℂ) = g.val := by ext i j; rfl
      rw [hmap] at hg
      have huk2 : (u ^ k) ^ 2 = 1 := by rw [← pow_mul, show k * 2 = d by omega, hu]
      rcases sq_eq_one_iff.mp huk2 with huk1 | hukm1
      · -- u^k = 1 → x ∈ ImTwistedQuot
        have hxim : x.val ∈ ImTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d := by
          apply complex_fullFixedQuot_eq_imTwistedQuot_of_half_pow (by omega) hd hddiv hgx hu hg
          obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq u (by norm_num : 0 < 2)
          exact ⟨w, hw, by rw [show d = 2 * k by omega, pow_mul, hw, huk1]⟩
        refine ⟨(⟨x.val, hxim⟩, 1), ?_⟩
        apply Subtype.ext; simp [Φ, ι, σ]
      · -- u^k = -1 → x * q0 ∈ ImTwistedQuot
        have hmul_mem : (x * q0).val ∈ ImTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d := by
          have hgq : QuotientGroup.mk (g * g0) = (x * q0).val := by
            rw [QuotientGroup.mk_mul, hgx]; rfl
          have hgg0 : (g * g0).valᵀ * J_mat ℂ (2 * ℓ) * (g * g0).val =
              (u * ζ ^ 2) • J_mat ℂ (2 * ℓ) := by
            simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]
            calc g0.valᵀ * g.valᵀ * J_mat ℂ (2 * ℓ) * (g.val * g0.val)
                = g0.valᵀ * (g.valᵀ * J_mat ℂ (2 * ℓ) * g.val) * g0.val := by
                  simp only [Matrix.mul_assoc]
              _ = g0.valᵀ * (u • J_mat ℂ (2 * ℓ)) * g0.val := by rw [hg]
              _ = u • (g0.valᵀ * J_mat ℂ (2 * ℓ) * g0.val) := by
                  simp only [Matrix.mul_smul, Matrix.smul_mul]
              _ = (u * ζ ^ 2) • J_mat ℂ (2 * ℓ) := by rw [hg0_sp, smul_smul]
          have hu' : (u * ζ ^ 2) ^ d = 1 := by
            rw [mul_pow, hu, one_mul, ← pow_mul, hζ2d]
          have huk' : (u * ζ ^ 2) ^ k = 1 := by
            rw [mul_pow, hukm1, ← pow_mul, show 2 * k = d by omega, hζd]; norm_num
          apply complex_fullFixedQuot_eq_imTwistedQuot_of_half_pow (by omega) hd hddiv hgq hu' hgg0
          obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (u * ζ ^ 2) (by norm_num : 0 < 2)
          exact ⟨w, hw, by rw [show d = 2 * k by omega, pow_mul, hw, huk']⟩
        refine ⟨(⟨(x * q0).val, hmul_mem⟩, Multiplicative.ofAdd (1 : ZMod 2)), ?_⟩
        change ι ⟨(x * q0).val, hmul_mem⟩ * σ (Multiplicative.ofAdd (1 : ZMod 2)) = x
        have hσ1 : σ (Multiplicative.ofAdd (1 : ZMod 2)) = q0 := by dsimp [σ]
        rw [hσ1]
        have hι : ι ⟨(x * q0).val, hmul_mem⟩ = x * q0 := Subtype.ext rfl
        rw [hι, mul_assoc, hq0_sq, mul_one]
  let eΦ := MulEquiv.ofBijective Φ hΦ_bij
  let eSp : ImTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d ≃* Sp_ad ℂ ℓ :=
    imTwistedQuotEquivSpAd ℂ (by omega) hd ⟨k, hk⟩
  exact eΦ.symm.trans (eSp.prodCongr (MulEquiv.refl _))

lemma real_part3_obstruction :
    ImTwistedQuot ℝ 4 (RingEquiv.refl ℝ) 4 < FullFixedQuot ℝ 4 (RingEquiv.refl ℝ) 4 ∧
      ¬ Nonempty (FullFixedQuot ℝ 4 (RingEquiv.refl ℝ) 4 ≃* Sp_ad ℝ 2) ∧
      ¬ Nonempty (FullFixedQuot ℝ 4 (RingEquiv.refl ℝ) 4 ≃* Sp_sc ℝ 2) := by
  have hd4 : (0 : ℕ) < 4 := by norm_num
  have hreal_pow4 : ∀ u : ℝ, u ^ 4 = 1 → u = 1 ∨ u = -1 := by
    intro u hu
    have hfac : (u ^ 2 - 1) * (u ^ 2 + 1) = 0 := by
      calc (u ^ 2 - 1) * (u ^ 2 + 1) = u ^ 4 - 1 := by ring
        _ = 0 := by rw [hu, sub_self]
    have hpos : u ^ 2 + 1 ≠ 0 := by nlinarith
    have hsq : u ^ 2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos)
    exact sq_eq_one_iff.mp hsq
  -- Well-defined multiplier u ∈ {1, -1} on FullFixedQuot ℝ 4 .refl 4
  have hmult_unique : ∀ (g1 g2 : SL ℝ 4) (u1 u2 : ℝ),
      QuotientGroup.mk g1 = (QuotientGroup.mk g2 : G_A ℝ 4 4) →
      g1.valᵀ * J_mat ℝ 4 * g1.val = u1 • J_mat ℝ 4 →
      g2.valᵀ * J_mat ℝ 4 * g2.val = u2 • J_mat ℝ 4 →
      u1 = u2 := by
    intro g1 g2 u1 u2 hq h1 h2
    have hmem : g2⁻¹ * g1 ∈ Z_d ℝ 4 4 := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hq,
        inv_mul_cancel]
    obtain ⟨z, hz4, hz⟩ := (mem_Z_d_iff hd4 _).mp hmem
    have hz2 : z ^ 2 = 1 := by rcases hreal_pow4 z hz4 with rfl | rfl <;> norm_num
    have hg1 : g1.val = z • g2.val := by
      have : g1 = g2 * (g2⁻¹ * g1) := by group
      have hv := congrArg Subtype.val this
      rw [Matrix.SpecialLinearGroup.coe_mul, hz, Matrix.mul_smul, mul_one] at hv
      exact hv
    have hrel : (z ^ 2 * u2) • J_mat ℝ 4 = u1 • J_mat ℝ 4 := by
      rw [← h1, hg1, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, h2, smul_smul, smul_smul, sq, mul_assoc]
    rw [hz2, one_mul] at hrel
    exact (smul_J_mat_inj hd4 hrel).symm
  -- Build multiplier homomorphism multHom : FullFixedQuot ℝ 4 .refl 4 →* Multiplicative (ZMod 2)
  have hex_u : ∀ q : FullFixedQuot ℝ 4 (RingEquiv.refl ℝ) 4,
      ∃ u : ℝ, (u = 1 ∨ u = -1) ∧
        ∀ g : SL ℝ 4, QuotientGroup.mk g = q.val →
          g.valᵀ * J_mat ℝ 4 * g.val = u • J_mat ℝ 4 := by
    intro q
    obtain ⟨g, hgx, u, hu4, hg⟩ := (mem_FullFixedQuot_iff hd4 q.val).mp q.prop
    have hmap : g.val.map (RingEquiv.refl ℝ) = g.val := by ext i j; rfl
    rw [hmap] at hg
    refine ⟨u, hreal_pow4 u hu4, fun g' hg' => ?_⟩
    have hmem : g⁻¹ * g' ∈ Z_d ℝ 4 4 := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hgx, hg',
        inv_mul_cancel]
    obtain ⟨z, hz4, hz⟩ := (mem_Z_d_iff hd4 _).mp hmem
    have hz2 : z ^ 2 = 1 := by rcases hreal_pow4 z hz4 with rfl | rfl <;> norm_num
    have hg'v : g'.val = z • g.val := by
      have : g' = g * (g⁻¹ * g') := by group
      have hv := congrArg Subtype.val this
      rw [Matrix.SpecialLinearGroup.coe_mul, hz, Matrix.mul_smul, mul_one] at hv
      exact hv
    rw [hg'v, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      hg, smul_smul, smul_smul, ← sq, hz2, one_mul]
  let multVal : FullFixedQuot ℝ 4 (RingEquiv.refl ℝ) 4 → ℝ := fun q => Classical.choose (hex_u q)
  have hmultVal_spec : ∀ q, (multVal q = 1 ∨ multVal q = -1) ∧
      ∀ g : SL ℝ 4, QuotientGroup.mk g = q.val →
        g.valᵀ * J_mat ℝ 4 * g.val = multVal q • J_mat ℝ 4 :=
    fun q => Classical.choose_spec (hex_u q)
  have hmultVal_eq : ∀ (q : FullFixedQuot ℝ 4 (RingEquiv.refl ℝ) 4) (g : SL ℝ 4) (u : ℝ),
      QuotientGroup.mk g = q.val → g.valᵀ * J_mat ℝ 4 * g.val = u • J_mat ℝ 4 →
      multVal q = u := fun q g u hq hg =>
    hmult_unique g g (multVal q) u rfl ((hmultVal_spec q).2 g hq) hg
  have hmultVal_mul : ∀ q1 q2, multVal (q1 * q2) = multVal q1 * multVal q2 := by
    intro q1 q2
    obtain ⟨g1, hg1⟩ := QuotientGroup.mk_surjective q1.val
    obtain ⟨g2, hg2⟩ := QuotientGroup.mk_surjective q2.val
    have h1 := (hmultVal_spec q1).2 g1 hg1
    have h2 := (hmultVal_spec q2).2 g2 hg2
    apply hmultVal_eq (q1 * q2) (g1 * g2) (multVal q1 * multVal q2)
    · rw [QuotientGroup.mk_mul, hg1, hg2]; rfl
    · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]
      calc g2.valᵀ * g1.valᵀ * J_mat ℝ 4 * (g1.val * g2.val)
          = g2.valᵀ * (g1.valᵀ * J_mat ℝ 4 * g1.val) * g2.val := by simp only [Matrix.mul_assoc]
        _ = g2.valᵀ * (multVal q1 • J_mat ℝ 4) * g2.val := by rw [h1]
        _ = multVal q1 • (g2.valᵀ * J_mat ℝ 4 * g2.val) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul]
        _ = (multVal q1 * multVal q2) • J_mat ℝ 4 := by rw [h2, smul_smul]
  let multHom : FullFixedQuot ℝ 4 (RingEquiv.refl ℝ) 4 →* Multiplicative (ZMod 2) :=
    { toFun := fun q => if multVal q = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
      map_one' := by
        have h1 : multVal 1 = 1 := hmultVal_eq 1 1 1 rfl (by simp)
        simp [h1]
      map_mul' := fun q1 q2 => by
        rw [hmultVal_mul]
        rcases (hmultVal_spec q1).1 with h1 | h1 <;> rcases (hmultVal_spec q2).1 with h2 | h2
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
        · rw [h1, h2]
          have hm : (-1 : ℝ) * (-1 : ℝ) = 1 := by norm_num
          have hne : (-1 : ℝ) ≠ 1 := by norm_num
          rw [hm, if_pos rfl, if_neg hne]
          change (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd ((1 : ZMod 2) + 1)
          have : (1 : ZMod 2) + 1 = 0 := by decide
          rw [this]; rfl }
  -- Explicit similitude matrix g0 = diag(1, -1, 1, -1) with g0ᵀ J₄ g0 = -J₄
  let d0 : Fin 4 → ℝ := fun i => (-1 : ℝ) ^ i.val
  let g0 : SL ℝ 4 := ⟨Matrix.diagonal d0, by
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    dsimp [d0]; norm_num⟩
  have hg0 : g0.valᵀ * J_mat ℝ 4 * g0.val = (-1 : ℝ) • J_mat ℝ 4 := by
    ext i j
    simp only [g0, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply, smul_eq_mul, J_mat_apply, d0]
    by_cases h : i.val + j.val + 1 = 4
    · rw [if_pos h]
      have hodd : i.val + j.val = 3 := by omega
      calc (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val
          = (-1 : ℝ) ^ i.val * ((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val) := by ring
        _ = (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ (i.val + j.val) := by rw [← pow_add]
        _ = (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ 3 := by rw [hodd]
        _ = -1 * (-1 : ℝ) ^ i.val := by norm_num
    · rw [if_neg h, mul_zero, zero_mul, mul_zero]
  have hq0_mem : (QuotientGroup.mk g0 : G_A ℝ 4 4) ∈ FullFixedQuot ℝ 4 (RingEquiv.refl ℝ) 4 := by
    rw [mem_FullFixedQuot_iff hd4]
    refine ⟨g0, rfl, -1, by norm_num, ?_⟩
    have hmap : g0.val.map (RingEquiv.refl ℝ) = g0.val := by ext i j; rfl
    rw [hmap]; exact hg0
  let q0 : FullFixedQuot ℝ 4 (RingEquiv.refl ℝ) 4 := ⟨QuotientGroup.mk g0, hq0_mem⟩
  have hq0_val : multVal q0 = -1 := hmultVal_eq q0 g0 (-1) rfl hg0
  have hq0_hom : multHom q0 ≠ 1 := by
    dsimp [multHom]; rw [hq0_val, if_neg (by norm_num : (-1 : ℝ) ≠ 1)]
    intro h
    have : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h
    exact absurd this (by decide)
  refine ⟨?_, ?_, ?_⟩
  · -- Strict inclusion ImTwistedQuot < FullFixedQuot
    refine lt_of_le_of_ne (imTwistedQuot_le_fullFixedQuot ℝ 4 (RingEquiv.refl ℝ) 4) ?_
    intro heq
    have hq0_im : q0.val ∈ ImTwistedQuot ℝ 4 (RingEquiv.refl ℝ) 4 := heq.symm ▸ q0.prop
    rcases hq0_im with ⟨m, hm, hmq⟩
    have hm_sp : m.valᵀ * J_mat ℝ 4 * m.val = (1 : ℝ) • J_mat ℝ 4 := by
      rw [one_smul]
      have h := (mem_FullFixedSL_iff m).mp hm
      have hmap : m.val.map (RingEquiv.refl ℝ) = m.val := by ext i j; rfl
      rwa [hmap] at h
    have h1 := hmultVal_eq q0 m 1 hmq hm_sp
    rw [hq0_val] at h1; norm_num at h1
  · -- ¬ Nonempty (FullFixedQuot ℝ 4 .refl 4 ≃* Sp_ad ℝ 2)
    rintro ⟨e⟩
    have htriv := hom_Sp_ad_commGroup_eq_one (by norm_num : (2 : ℝ) ≠ 0)
      (by norm_num : (3 : ℝ) ≠ 0) (multHom.comp e.symm.toMonoidHom) (e q0)
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] at htriv
    exact hq0_hom htriv
  · -- ¬ Nonempty (FullFixedQuot ℝ 4 .refl 4 ≃* Sp_sc ℝ 2)
    rintro ⟨e⟩
    have htriv := hom_Sp_sc_commGroup_eq_one (by norm_num : (2 : ℝ) ≠ 0)
      (by norm_num : (3 : ℝ) ≠ 0) (multHom.comp e.symm.toMonoidHom) (e q0)
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] at htriv
    exact hq0_hom htriv

-- -----------------------------------------------------------------------------
-- Section 6: Part 4 — Order-2 ring automorphism θ on type A_ℓ (m = ℓ + 1 ≥ 3)
-- -----------------------------------------------------------------------------

lemma mem_subgroupOf_Z_d_of_le_fullFixedSL {R : Type*} [CommRing R] {m d : ℕ} {θ : R ≃+* R}
    (hm : 0 < m) (hd : 0 < d) {H : Subgroup (SL R m)} (hH : H ≤ FullFixedSL R m θ) (g : H) :
    g ∈ (Z_d R m d).subgroupOf H ↔
      ∃ u : R, u ^ d = 1 ∧ u * θ u = 1 ∧ g.val.val = u • (1 : Matrix (Fin m) (Fin m) R) := by
  rw [Subgroup.mem_subgroupOf, mem_Z_d_iff hd]
  constructor
  · rintro ⟨u, hud, hgu⟩
    have hfix : (g.val.val.map θ)ᵀ * J_mat R m * g.val.val = J_mat R m :=
      (mem_FullFixedSL_iff g.val).mp (hH g.prop)
    rw [hgu, mat_map_smul, mat_map_one] at hfix
    have huθ : (u * θ u) • J_mat R m = (1 : R) • J_mat R m := by
      rw [one_smul]
      simpa [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        one_mul, mul_one, mul_comm] using hfix
    have hnorm : u * θ u = 1 := smul_J_mat_inj hm huθ
    exact ⟨u, hud, hnorm, hgu⟩
  · rintro ⟨u, hud, _, hgu⟩
    exact ⟨u, hud, hgu⟩

/-- Ring-level sufficiency: equal `{u | u^d = 1 ∧ u * θ u = 1}` sets give isomorphic quotients
for ANY subgroup `H ≤ FullFixedSL R m θ` (covers both `ImTwistedQuot` and `ElemTwistedQuot`). -/
noncomputable def mapQuotEquivOfSameUnitaryRoots {R : Type*} [CommRing R] {m d₁ d₂ : ℕ}
    {θ : R ≃+* R} (hm : 0 < m) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {H : Subgroup (SL R m)} (hH : H ≤ FullFixedSL R m θ)
    (heq : {u : R | u ^ d₁ = 1 ∧ u * θ u = 1} = {u : R | u ^ d₂ = 1 ∧ u * θ u = 1}) :
    H.map (QuotientGroup.mk' (Z_d R m d₁)) ≃* H.map (QuotientGroup.mk' (Z_d R m d₂)) := by
  have hsub : (Z_d R m d₁).subgroupOf H = (Z_d R m d₂).subgroupOf H := by
    ext g
    rw [mem_subgroupOf_Z_d_of_le_fullFixedSL hm hd₁ hH,
      mem_subgroupOf_Z_d_of_le_fullFixedSL hm hd₂ hH]
    constructor
    · rintro ⟨u, h1, h2, hgu⟩
      have hmem : u ∈ {u : R | u ^ d₂ = 1 ∧ u * θ u = 1} := by rw [← heq]; exact ⟨h1, h2⟩
      exact ⟨u, hmem.1, hmem.2, hgu⟩
    · rintro ⟨u, h1, h2, hgu⟩
      have hmem : u ∈ {u : R | u ^ d₁ = 1 ∧ u * θ u = 1} := by rw [heq]; exact ⟨h1, h2⟩
      exact ⟨u, hmem.1, hmem.2, hgu⟩
  exact (mapMkEquivQuot (Z_d R m d₁) H).trans
    ((QuotientGroup.quotientMulEquivOfEq hsub).trans (mapMkEquivQuot (Z_d R m d₂) H).symm)

-- Subgroup U_m(K, θ) ≤ Kˣ of norm-one m-th roots of unity
def unitaryRootSubgroup (K : Type*) [Field K] (θ : K ≃+* K) (m : ℕ) : Subgroup Kˣ where
  carrier := {u : Kˣ | (u : K) ^ m = 1 ∧ (u : K) * θ (u : K) = 1}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨by simp [mul_pow, ha1, hb1], ?_⟩
    simp only [Units.val_mul, map_mul]
    calc (a : K) * (b : K) * (θ (a : K) * θ (b : K))
        = ((a : K) * θ (a : K)) * ((b : K) * θ (b : K)) := by ring
      _ = 1 := by rw [ha2, hb2, mul_one]
  inv_mem' := by
    rintro a ⟨ha1, ha2⟩
    refine ⟨?_, ?_⟩
    · simp only [Units.val_inv_eq_inv_val, inv_pow, ha1, inv_one]
    · simp only [Units.val_inv_eq_inv_val, map_inv₀]
      rw [← mul_inv, ha2, inv_one]

def unitaryRootSubgroup_equiv {K : Type*} [Field K] {θ : K ≃+* K} {m : ℕ} (hm : 0 < m) :
    unitaryRootSubgroup K θ m ≃ {u : K // u ^ m = 1 ∧ u * θ u = 1} where
  toFun u := ⟨(u.val : K), u.prop⟩
  invFun u :=
    have hne : u.val ≠ 0 := by
      intro h0
      have h1 := u.prop.1
      rw [h0, zero_pow (Nat.ne_of_gt hm)] at h1
      exact zero_ne_one h1
    ⟨Units.mk0 u.val hne, u.prop⟩
  left_inv u := by apply Subtype.ext; apply Units.ext; rfl
  right_inv u := by apply Subtype.ext; rfl

lemma unitaryRootSubgroup_finite {K : Type*} [Field K] {θ : K ≃+* K} {m : ℕ} (hm : 0 < m) :
    Finite (unitaryRootSubgroup K θ m) := by
  classical
  let p : Polynomial K := Polynomial.X ^ m - 1
  have hp : p ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : Polynomial K => q.coeff 0) h0
    have hm0 : m ≠ 0 := Nat.ne_of_gt hm
    simp [p, Polynomial.coeff_X_pow, hm0.symm] at hcoeff
  have hmem : ∀ u : unitaryRootSubgroup K θ m, (u.val : K) ∈ p.roots.toFinset := by
    intro u
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    simp [p, u.prop.1]
  have hinj : Function.Injective
      (fun u : unitaryRootSubgroup K θ m => (⟨(u.val : K), hmem u⟩ : p.roots.toFinset)) := by
    intro a b hab
    apply Subtype.ext; apply Units.ext
    exact congrArg Subtype.val hab
  exact Finite.of_injective _ hinj

lemma unitaryRootSubgroup_card_dvd {K : Type*} [Field K] {θ : K ≃+* K} {m d : ℕ}
    (hm : 0 < m) (hd : 0 < d) (hdm : d ∣ m) :
    let U := unitaryRootSubgroup K θ m
    let Ud : Subgroup U :=
      { carrier := {x | x ^ d = 1}
        one_mem' := one_pow d
        mul_mem' := fun {a b} ha hb => by change (a * b) ^ d = 1; rw [mul_pow, ha, hb, one_mul]
        inv_mem' := fun {a} ha => by change a⁻¹ ^ d = 1; rw [inv_pow, ha, inv_one] }
    Nat.card Ud = Nat.gcd d (unitaryRootsCount K θ m) ∧
      (∀ d' : ℕ, 0 < d' → d' ∣ m →
        Nat.gcd d (unitaryRootsCount K θ m) = Nat.gcd d' (unitaryRootsCount K θ m) →
        {u : K | u ^ d = 1 ∧ u * θ u = 1} = {u : K | u ^ d' = 1 ∧ u * θ u = 1}) := by
  intro U Ud
  have hfin : Finite U := unitaryRootSubgroup_finite hm
  have hcyc : IsCyclic U :=
    isCyclic_of_injective_ringHom ((Units.coeHom K).comp U.subtype)
      (Units.val_injective.comp Subtype.val_injective)
  have hM_eq : Nat.card U = unitaryRootsCount K θ m :=
    Nat.card_congr (unitaryRootSubgroup_equiv hm)
  set M := unitaryRootsCount K θ m
  have hM_pos : 0 < M := by
    rw [← hM_eq]
    have : Nonempty U := ⟨1⟩
    exact Nat.card_pos
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hord : orderOf g = M := by
    have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr (fun x _ => hg x)
    calc orderOf g = Nat.card (Subgroup.zpowers g) := (Nat.card_zpowers g).symm
      _ = Nat.card (⊤ : Subgroup U) := by rw [htop]
      _ = Nat.card U := Nat.card_congr Subgroup.topEquiv.toEquiv
      _ = M := hM_eq
  let φ : Fin M → U := fun j => g ^ j.val
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    by_contra hne
    have hlt_or : a.val < b.val ∨ b.val < a.val := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    rcases hlt_or with hlt | hlt
    · have hpow : g ^ (b.val - a.val) = 1 := by
        have h1 : g ^ a.val * g ^ (b.val - a.val) = g ^ a.val := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]; exact hab.symm
        exact mul_left_cancel (h1.trans (mul_one _).symm)
      have hle := orderOf_le_of_pow_eq_one (by omega : 0 < b.val - a.val) hpow
      omega
    · have hpow : g ^ (a.val - b.val) = 1 := by
        have h1 : g ^ b.val * g ^ (a.val - b.val) = g ^ b.val := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]; exact hab
        exact mul_left_cancel (h1.trans (mul_one _).symm)
      have hle := orderOf_le_of_pow_eq_one (by omega : 0 < a.val - b.val) hpow
      omega
  have hφ_bij : Function.Bijective φ := by
    let : Fintype U := Fintype.ofFinite U
    have hcard : Fintype.card (Fin M) = Fintype.card U := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hM_eq]
    exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩
  -- Characterization of (g ^ j) ^ t = 1 for any t > 0
  have hpow_iff : ∀ (t : ℕ) (j : Fin M), (g ^ j.val) ^ t = 1 ↔ (M / Nat.gcd t M) ∣ j.val := by
    intro t j
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord]
    set c := Nat.gcd t M
    have hc_pos : 0 < c := Nat.gcd_pos_of_pos_right t hM_pos
    have hcM : c ∣ M := Nat.gcd_dvd_right t M
    have hct : c ∣ t := Nat.gcd_dvd_left t M
    have hcop : Nat.Coprime (t / c) (M / c) := by
      have := Nat.coprime_div_gcd_div_gcd hc_pos (m := t) (n := M)
      exact this
    have hM_eq_c : M = c * (M / c) := (Nat.mul_div_cancel' hcM).symm
    have ht_eq_c : t = c * (t / c) := (Nat.mul_div_cancel' hct).symm
    constructor
    · intro hdvd
      have h1 : c * (M / c) ∣ c * (j.val * (t / c)) := by
        rw [← hM_eq_c]
        have : c * (j.val * (t / c)) = j.val * (c * (t / c)) := by ring
        rw [this, ← ht_eq_c]; exact hdvd
      have h2 : M / c ∣ j.val * (t / c) := (Nat.mul_dvd_mul_iff_left hc_pos).mp h1
      exact hcop.symm.dvd_of_dvd_mul_right h2
    · rintro ⟨r, hr⟩
      refine ⟨r * (t / c), ?_⟩
      calc j.val * t = ((M / c) * r) * (c * (t / c)) := by rw [hr, ← ht_eq_c]
        _ = (c * (M / c)) * (r * (t / c)) := by ring
        _ = M * (r * (t / c)) := by rw [← hM_eq_c]
  constructor
  · -- Nat.card Ud = Nat.gcd d M
    set c := Nat.gcd d M
    set q := M / c
    have hc_pos : 0 < c := Nat.gcd_pos_of_pos_right d hM_pos
    have hcM : c ∣ M := Nat.gcd_dvd_right d M
    have hcq : c * q = M := Nat.mul_div_cancel' hcM
    have hq_pos : 0 < q := by
      by_contra h0; push Not at h0
      have : q = 0 := Nat.eq_zero_of_le_zero h0
      rw [this, mul_zero] at hcq; omega
    let ψ : Fin c → Ud := fun r =>
      ⟨g ^ (r.val * q), by
        change (g ^ (r.val * q)) ^ d = 1
        have hlt : r.val * q < M := by
          calc r.val * q < c * q := Nat.mul_lt_mul_of_pos_right r.isLt hq_pos
            _ = M := hcq
        exact (hpow_iff d ⟨r.val * q, hlt⟩).mpr ⟨r.val, by ring⟩⟩
    have hψ_bij : Function.Bijective ψ := by
      constructor
      · intro r1 r2 hr
        have hlt1 : r1.val * q < M := by
          calc r1.val * q < c * q := Nat.mul_lt_mul_of_pos_right r1.isLt hq_pos
            _ = M := hcq
        have hlt2 : r2.val * q < M := by
          calc r2.val * q < c * q := Nat.mul_lt_mul_of_pos_right r2.isLt hq_pos
            _ = M := hcq
        have heq : φ ⟨r1.val * q, hlt1⟩ = φ ⟨r2.val * q, hlt2⟩ := congrArg Subtype.val hr
        have hval := congrArg Fin.val (hφ_inj heq)
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hq_pos hval)
      · rintro ⟨x, hx⟩
        obtain ⟨j, rfl⟩ := hφ_bij.2 x
        obtain ⟨r, hr⟩ := (hpow_iff d j).mp hx
        have hr_lt : r < c := by
          by_contra hge; push Not at hge
          have : M ≤ j.val := by
            calc M = c * q := hcq.symm
              _ ≤ r * q := Nat.mul_le_mul_right q hge
              _ = q * r := mul_comm _ _
              _ = j.val := hr.symm
          omega
        refine ⟨⟨r, hr_lt⟩, Subtype.ext ?_⟩
        dsimp [ψ, φ]; rw [hr, mul_comm]
    calc Nat.card Ud = Nat.card (Fin c) := (Nat.card_congr (Equiv.ofBijective ψ hψ_bij)).symm
      _ = c := Nat.card_fin c
  · -- Equal gcd implies equal unitary root sets
    intro d' hd' hd'm hgcd
    ext u
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hud, hunorm⟩
      have hum : u ^ m = 1 := by
        obtain ⟨t, ht⟩ := hdm; rw [ht, pow_mul, hud, one_pow]
      have hne : u ≠ 0 := by
        intro h0; rw [h0, zero_pow (Nat.ne_of_gt hd)] at hud; exact zero_ne_one hud
      let x : U := ⟨Units.mk0 u hne, hum, hunorm⟩
      obtain ⟨j, hj⟩ := hφ_bij.2 x
      dsimp [φ] at hj
      have hxd : x ^ d = 1 := by
        apply Subtype.ext; apply Units.ext
        simpa [x] using hud
      have hgj : (g ^ j.val) ^ d = 1 := by rw [hj]; exact hxd
      have hdvd : (M / Nat.gcd d M) ∣ j.val := (hpow_iff d j).mp hgj
      rw [hgcd] at hdvd
      have hxd' : x ^ d' = 1 := by rw [← hj]; exact (hpow_iff d' j).mpr hdvd
      exact ⟨by simpa [x] using congrArg (fun z : U => (z.val : K)) hxd', hunorm⟩
    · rintro ⟨hud', hunorm⟩
      have hum : u ^ m = 1 := by
        obtain ⟨t, ht⟩ := hd'm; rw [ht, pow_mul, hud', one_pow]
      have hne : u ≠ 0 := by
        intro h0; rw [h0, zero_pow (Nat.ne_of_gt hd')] at hud'; exact zero_ne_one hud'
      let x : U := ⟨Units.mk0 u hne, hum, hunorm⟩
      obtain ⟨j, hj⟩ := hφ_bij.2 x
      dsimp [φ] at hj
      have hxd' : x ^ d' = 1 := by
        apply Subtype.ext; apply Units.ext
        simpa [x] using hud'
      have hgj' : (g ^ j.val) ^ d' = 1 := by rw [hj]; exact hxd'
      have hdvd : (M / Nat.gcd d' M) ∣ j.val := (hpow_iff d' j).mp hgj'
      rw [← hgcd] at hdvd
      have hxd : x ^ d = 1 := by rw [← hj]; exact (hpow_iff d j).mpr hdvd
      exact ⟨by simpa [x] using congrArg (fun z : U => (z.val : K)) hxd, hunorm⟩

-- Helper: non-zero trace and skew-trace elements for any order-2 involution θ ≠ id on a field K
lemma exists_skew_ne_zero {K : Type*} [Field K] {θ : K ≃+* K}
    (hθ : ∀ x, θ (θ x) = x) (hθ_ne : θ ≠ RingEquiv.refl K) :
    ∃ t : K, t ≠ 0 ∧ θ t = -t := by
  have hex : ∃ x : K, θ x ≠ x := by
    by_contra hall; push Not at hall
    exact hθ_ne (RingEquiv.ext hall)
  obtain ⟨x, hx⟩ := hex
  refine ⟨x - θ x, sub_ne_zero.mpr hx.symm, ?_⟩
  rw [map_sub, hθ]; ring

lemma exists_trace_ne_zero {K : Type*} [Field K] {θ : K ≃+* K}
    (hθ_ne : θ ≠ RingEquiv.refl K) :
    ∃ y : K, y + θ y ≠ 0 := by
  by_contra hall; push Not at hall
  have h1 : (1 : K) + 1 = 0 := by simpa using hall 1
  have hneg : ∀ z : K, -z = z := fun z => by
    have : z + z = 0 := by
      calc z + z = (1 + 1) * z := by ring
        _ = 0 := by rw [h1, zero_mul]
    exact eq_neg_of_add_eq_zero_right this |>.symm
  apply hθ_ne
  apply RingEquiv.ext
  intro z
  have hz := hall z
  have : θ z = -z := eq_neg_of_add_eq_zero_right hz
  rw [this, hneg z]; rfl

-- Helper: diagonal matrix in SL K m
lemma det_add_two_elemMat_diag {R : Type*} [CommRing R] {m : ℕ}
    {a b c d : Fin m} (hab : a ≠ b) (hcd : c ≠ d) (hbc : b ≠ c) (t s : R) :
    (1 + t • elemMat R a b + s • elemMat R c d).det = 1 := by
  have hmul : (1 + t • elemMat R a b) * (1 + s • elemMat R c d) =
      1 + t • elemMat R a b + s • elemMat R c d := by
    simp only [mul_add, add_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
      elemMat_mul_elemMat_of_ne hbc, smul_zero, add_zero, add_assoc]
  rw [← hmul, Matrix.det_mul, det_one_add_smul_elemMat hab, det_one_add_smul_elemMat hcd, one_mul]

lemma det_typeIIb_gen {R : Type*} [CommRing R] {m : ℕ} {i k i' : Fin m}
    (hik : i ≠ k) (hki' : k ≠ i') (hii' : i ≠ i') (a c b : R) :
    (1 + a • elemMat R i k + c • elemMat R k i' + b • elemMat R i i').det = 1 := by
  have hmul : (1 + a • elemMat R i k) * (1 + c • elemMat R k i') *
      (1 + (b - a * c) • elemMat R i i') =
      1 + a • elemMat R i k + c • elemMat R k i' + b • elemMat R i i' := by
    simp only [mul_add, add_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
      elemMat_mul_elemMat_of_eq, elemMat_mul_elemMat_of_ne hik.symm,
      elemMat_mul_elemMat_of_ne hii'.symm, smul_zero, add_zero, smul_smul]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [← hmul, Matrix.det_mul, Matrix.det_mul, det_one_add_smul_elemMat hik,
    det_one_add_smul_elemMat hki', det_one_add_smul_elemMat hii', one_mul, one_mul]

-- Diagonal matrix H_{a,b}(u) ∈ ElemTwistedSL K m θ for any pair (a, b) with disjoint duals
-- and any u with u * θ u = 1: puts u at a, a', u⁻¹ at b, b', and 1 elsewhere!
lemma H_pair_mem_elemTwistedSL {K : Type*} [Field K] {m : ℕ} {θ : K ≃+* K}
    {a b a' b' : Fin m} (hab : a ≠ b) (habm : a.val + b.val + 1 ≠ m)
    (ha2 : 2 * a.val + 1 ≠ m) (hb2 : 2 * b.val + 1 ≠ m)
    (haa' : a.val + a'.val + 1 = m) (hbb' : b.val + b'.val + 1 = m)
    {u : K} (hu : u * θ u = 1) :
    ∃ g ∈ ElemTwistedSL K m θ,
      g.val = 1 + (u - 1) • elemMat K a a + (u - 1) • elemMat K a' a' +
        (u⁻¹ - 1) • elemMat K b b + (u⁻¹ - 1) • elemMat K b' b' := by
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, zero_mul] at hu; exact zero_ne_one hu
  have hθu : θ u = u⁻¹ := eq_inv_of_mul_eq_one_right hu
  have hθu_inv : θ u⁻¹ = u := by rw [map_inv₀, hθu, inv_inv]
  have ha'b' : a' ≠ b' := by intro h; apply hab; ext; have := congrArg Fin.val h; omega
  have hab' : a ≠ b' := by intro h; apply habm; have := congrArg Fin.val h; omega
  have ha'b : a' ≠ b := by intro h; apply habm; have := congrArg Fin.val h; omega
  have haa'_ne : a ≠ a' := by intro h; apply ha2; have := congrArg Fin.val h; omega
  have hbb'_ne : b ≠ b' := by intro h; apply hb2; have := congrArg Fin.val h; omega
  set ε : K := (-1 : K) ^ (a.val + b.val + 1)
  have hε2 : ε * ε = 1 := by
    dsimp [ε]; rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  let Xp : K → SL K m := fun t =>
    ⟨1 + t • elemMat K a b + (ε * θ t) • elemMat K b' a',
      det_add_two_elemMat_diag hab ha'b'.symm hbb'_ne t (ε * θ t)⟩
  let Xm : K → SL K m := fun t =>
    ⟨1 + t • elemMat K b a + (ε * θ t) • elemMat K a' b',
      det_add_two_elemMat_diag hab.symm ha'b' haa'_ne t (ε * θ t)⟩
  have hXp_mem : ∀ t : K, Xp t ∈ ElemTwistedSL K m θ := fun t =>
    Subgroup.subset_closure (Or.inr (Or.inl ⟨a, b, b', a', t, hab, habm, ha2, hb2,
      by omega, by omega, rfl⟩))
  have hXm_mem : ∀ t : K, Xm t ∈ ElemTwistedSL K m θ := fun t => by
    refine Subgroup.subset_closure (Or.inr (Or.inl ⟨b, a, a', b', t, hab.symm, by omega,
      hb2, ha2, by omega, by omega, ?_⟩))
    have : b.val + a.val + 1 = a.val + b.val + 1 := by omega
    simp [Xm, ε, this]
  let W : K → SL K m := fun r => Xp r * Xm (-r⁻¹) * Xp r
  have hW_mem : ∀ r : K, W r ∈ ElemTwistedSL K m θ := fun r =>
    mul_mem (mul_mem (hXp_mem r) (hXm_mem (-r⁻¹))) (hXp_mem r)
  have hW_val : ∀ {r : K}, r ≠ 0 →
      (W r).val = 1 - elemMat K a a - elemMat K b b - elemMat K a' a' - elemMat K b' b' +
        r • elemMat K a b + (-r⁻¹) • elemMat K b a +
        (ε * θ r) • elemMat K b' a' + (-(ε * (θ r)⁻¹)) • elemMat K a' b' := by
    intro r hr
    change (Xp r).val * (Xm (-r⁻¹)).val * (Xp r).val = _
    dsimp [Xp, Xm]
    have hθr : θ r ≠ 0 := fun h0 => hr (θ.injective (h0.trans (map_zero θ).symm))
    simp only [map_neg, map_inv₀, mul_neg, mul_add, add_mul, one_mul, mul_one,
      Matrix.mul_smul, Matrix.smul_mul, elemMat_mul_elemMat_of_eq,
      elemMat_mul_elemMat_of_ne hab.symm, elemMat_mul_elemMat_of_ne ha'b',
      elemMat_mul_elemMat_of_ne hab', elemMat_mul_elemMat_of_ne hab'.symm,
      elemMat_mul_elemMat_of_ne ha'b, elemMat_mul_elemMat_of_ne ha'b.symm,
      elemMat_mul_elemMat_of_ne haa'_ne.symm, elemMat_mul_elemMat_of_ne hbb'_ne,
      smul_zero, add_zero, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hεne : ε ≠ 0 := by dsimp [ε]; exact pow_ne_zero _ (by norm_num)
    field_simp [hr, hθr, hεne]
    linear_combination (-elemMat K b' b' i j * θ r * r - elemMat K a' a' i j * θ r * r -
      elemMat K b' a' i j * ε * θ r ^ 2 * r) * hε2
  refine ⟨W u * W (-1), mul_mem (hW_mem u) (hW_mem (-1)), ?_⟩
  change (W u).val * (W (-1)).val = _
  rw [hW_val hu_ne, hW_val (by norm_num : (-1 : K) ≠ 0)]
  have hθn1 : θ (-1) = -1 := by simp
  rw [hθn1, hθu]
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one,
    Matrix.mul_smul, Matrix.smul_mul, elemMat_mul_elemMat_of_eq,
    elemMat_mul_elemMat_of_ne hab, elemMat_mul_elemMat_of_ne hab.symm,
    elemMat_mul_elemMat_of_ne ha'b', elemMat_mul_elemMat_of_ne ha'b'.symm,
    elemMat_mul_elemMat_of_ne hab', elemMat_mul_elemMat_of_ne hab'.symm,
    elemMat_mul_elemMat_of_ne ha'b, elemMat_mul_elemMat_of_ne ha'b.symm,
    elemMat_mul_elemMat_of_ne haa'_ne, elemMat_mul_elemMat_of_ne haa'_ne.symm,
    elemMat_mul_elemMat_of_ne hbb'_ne, elemMat_mul_elemMat_of_ne hbb'_ne.symm,
    smul_zero, add_zero, sub_zero, smul_smul, inv_inv]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hu_ne]
  linear_combination (elemMat K b' b' i j + elemMat K a' a' i j * u ^ 2) * hε2

-- Odd-dimension SU_3 diagonal matrix diag(r, r⁻², r) on (0, k, 2k) ∈ ElemTwistedSL K (2k+1) θ
lemma SU3_diag_mem_elemTwistedSL {K : Type*} [Field K] {k : ℕ} {θ : K ≃+* K}
    (hk : 1 ≤ k) (hθ : ∀ x, θ (θ x) = x) (hθ_ne : θ ≠ RingEquiv.refl K)
    {r : K} (hr : r * θ r = 1) :
    let m := 2 * k + 1
    let i0 : Fin m := ⟨0, by omega⟩
    let mid : Fin m := ⟨k, by omega⟩
    let i2 : Fin m := ⟨2 * k, by omega⟩
    ∃ g ∈ ElemTwistedSL K m θ,
      g.val = 1 + (r - 1) • elemMat K i0 i0 + ((r ^ 2)⁻¹ - 1) • elemMat K mid mid +
        (r - 1) • elemMat K i2 i2 := by
  intro m i0 mid i2
  by_cases hr1 : r = 1
  · subst hr1
    refine ⟨1, one_mem _, ?_⟩
    simp
  have hr_ne : r ≠ 0 := by intro h0; rw [h0, zero_mul] at hr; exact zero_ne_one hr
  have hθr : θ r = r⁻¹ := eq_inv_of_mul_eq_one_right hr
  have h0m : i0 ≠ mid := by intro h; have := congrArg Fin.val h; dsimp [i0, mid] at this; omega
  have hm2 : mid ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [mid, i2] at this; omega
  have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  set ε : K := (-1 : K) ^ k
  have hε2 : ε * ε = 1 := by dsimp [ε]; rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hsign1 : (-1 : K) ^ (i0.val + mid.val + 1) = -ε := by
    dsimp [i0, mid, ε]; rw [zero_add, pow_succ]; ring
  have hsign2 : (-1 : K) ^ (i2.val + mid.val + 1) = -ε := by
    dsimp [i2, mid, ε]
    have : 2 * k + k + 1 = 2 * k + (k + 1) := by omega
    rw [this, pow_add, pow_mul, show (-1 : K) ^ 2 = 1 by norm_num, one_pow, one_mul, pow_succ]
    ring
  -- Type IIb upper and lower generators on (i0, mid, i2)
  let Xp : (a b : K) → (b + θ b + ε * (a * θ a) = 0) → SL K m := fun a b _ =>
    ⟨1 + a • elemMat K i0 mid + (-ε * θ a) • elemMat K mid i2 + b • elemMat K i0 i2,
      det_typeIIb_gen h0m hm2 h02 a (-ε * θ a) b⟩
  let Xm : (a b : K) → (b + θ b + ε * (a * θ a) = 0) → SL K m := fun a b _ =>
    ⟨1 + a • elemMat K i2 mid + (-ε * θ a) • elemMat K mid i0 + b • elemMat K i2 i0,
      det_typeIIb_gen hm2.symm h0m.symm h02.symm a (-ε * θ a) b⟩
  have hXp_mem : ∀ a b h, Xp a b h ∈ ElemTwistedSL K m θ := fun a b h => by
    refine Subgroup.subset_closure (Or.inr (Or.inr ⟨i0, mid, i2, a, b, by dsimp [mid, m],
      h0m, by dsimp [i0, i2, m]; omega, ?_, ?_⟩))
    · dsimp [i0, mid]; rw [pow_zero, one_mul]; exact h
    · dsimp [Xp]; rw [hsign1]
  have hXm_mem : ∀ a b h, Xm a b h ∈ ElemTwistedSL K m θ := fun a b h => by
    refine Subgroup.subset_closure (Or.inr (Or.inr ⟨i2, mid, i0, a, b, by dsimp [mid, m],
      hm2.symm, by dsimp [i0, i2, m], ?_, ?_⟩))
    · dsimp [i2, mid]; rw [pow_mul, show (-1 : K) ^ 2 = 1 by norm_num, one_pow, one_mul]; exact h
    · dsimp [Xm]; rw [hsign2]
  -- Weyl matrix W(a, b) = antidiag(b, -θ(b)/b, 1/θ(b)) for any b ≠ 0 and valid (a, b)
  have hW_mem : ∀ (a b : K) (hb : b ≠ 0) (hrel : b + θ b + ε * (a * θ a) = 0),
      ∃ w ∈ ElemTwistedSL K m θ,
        w.val = 1 - elemMat K i0 i0 - elemMat K mid mid - elemMat K i2 i2 +
          b • elemMat K i0 i2 + (-(θ b / b)) • elemMat K mid mid + (θ b)⁻¹ • elemMat K i2 i0 := by
    intro a b hb hrel
    have hθb : θ b ≠ 0 := fun h0 => hb (θ.injective (h0.trans (map_zero θ).symm))
    have hrel2 : (θ b)⁻¹ + θ (θ b)⁻¹ + ε * ((-a / b) * θ (-a / b)) = 0 := by
      rw [map_inv₀, hθ, map_div₀, map_neg]
      have h1 : (θ b)⁻¹ + b⁻¹ + ε * (-a / b * (-θ a / θ b)) =
          (b + θ b + ε * (a * θ a)) / (b * θ b) := by
        field_simp [hb, hθb]
      rw [h1, hrel, zero_div]
    have hrel3 : b + θ b + ε * ((a * θ b / b) * θ (a * θ b / b)) = 0 := by
      rw [map_div₀, map_mul, hθ]
      have h1 : a * θ b / b * (θ a * b / θ b) = a * θ a := by field_simp [hb, hθb]
      rw [h1]; exact hrel
    refine ⟨Xp a b hrel * Xm (-a / b) (θ b)⁻¹ hrel2 * Xp (a * θ b / b) b hrel3,
      mul_mem (mul_mem (hXp_mem _ _ hrel) (hXm_mem _ _ hrel2)) (hXp_mem _ _ hrel3), ?_⟩
    change (Xp a b hrel).val * (Xm (-a / b) (θ b)⁻¹ hrel2).val *
        (Xp (a * θ b / b) b hrel3).val = _
    have hM12 : (Xp a b hrel).val * (Xm (-a / b) (θ b)⁻¹ hrel2).val =
        1 - elemMat K i0 i0 - elemMat K mid mid - elemMat K i2 i2 +
          b • elemMat K i0 i2 + (-(θ b / b)) • elemMat K mid mid +
          (-ε * θ a) • elemMat K mid i2 + (θ b)⁻¹ • elemMat K i2 i0 +
          (-a / b) • elemMat K i2 mid + elemMat K i2 i2 := by
      dsimp [Xp, Xm]
      simp only [map_div₀, map_neg, mul_add, add_mul, one_mul, mul_one,
        Matrix.mul_smul, Matrix.smul_mul, elemMat_mul_elemMat_of_eq,
        elemMat_mul_elemMat_of_ne hm2, elemMat_mul_elemMat_of_ne hm2.symm,
        smul_zero, add_zero, smul_smul]
      have hc00 : (1 : K) + a * (-ε * (-θ a / θ b)) + b * (θ b)⁻¹ = 0 := by
        have : (1 : K) + a * (-ε * (-θ a / θ b)) + b * (θ b)⁻¹ =
            (b + θ b + ε * (a * θ a)) / θ b := by field_simp [hθb]; ring
        rw [this, hrel, zero_div]
      have hc01 : a + b * (-a / b) = 0 := by field_simp [hb]; ring
      have hc10 : -ε * (-θ a / θ b) + -ε * θ a * (θ b)⁻¹ = 0 := by field_simp [hθb]; ring
      have hc11 : (1 : K) + -ε * θ a * (-a / b) = -(θ b / b) := by
        have : (1 : K) + -ε * θ a * (-a / b) + θ b / b =
            (b + θ b + ε * (a * θ a)) / b := by field_simp [hb]; ring
        rw [hrel, zero_div] at this
        exact eq_neg_of_add_eq_zero_left this
      ext x y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination hc00 * elemMat K i0 i0 x y + hc01 * elemMat K i0 mid x y +
        hc10 * elemMat K mid i0 x y + hc11 * elemMat K mid mid x y
    rw [hM12]
    dsimp [Xp]
    simp only [map_div₀, map_mul, hθ, mul_add, add_mul, sub_mul, one_mul, mul_one,
      Matrix.mul_smul, Matrix.smul_mul, elemMat_mul_elemMat_of_eq,
      elemMat_mul_elemMat_of_ne h0m, elemMat_mul_elemMat_of_ne h0m.symm,
      elemMat_mul_elemMat_of_ne hm2.symm, elemMat_mul_elemMat_of_ne h02.symm,
      smul_zero, add_zero, sub_zero, smul_smul]
    have hc12 : -ε * θ a + -(θ b / b) * (-ε * (θ a * b / θ b)) = 0 := by
      field_simp [hb, hθb]; ring
    have hc21 : -a / b + (θ b)⁻¹ * (a * θ b / b) = 0 := by field_simp [hb, hθb]; ring
    have hc22 : (1 : K) + -a / b * (-ε * (θ a * b / θ b)) + (θ b)⁻¹ * b = 0 := by
      have : (1 : K) + -a / b * (-ε * (θ a * b / θ b)) + (θ b)⁻¹ * b =
          (b + θ b + ε * (a * θ a)) / θ b := by field_simp [hb, hθb]; ring
      rw [this, hrel, zero_div]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination hc12 * elemMat K mid i2 x y + hc21 * elemMat K i2 mid x y +
      hc22 * elemMat K i2 i2 x y
  -- Square of W(a, b) is diag(b / θ b, (θ b / b)^2, b / θ b) on (i0, mid, i2)
  have hW_sq : ∀ (a b : K) (hb : b ≠ 0) (hrel : b + θ b + ε * (a * θ a) = 0),
      ∃ g ∈ ElemTwistedSL K m θ,
        g.val = 1 + (b / θ b - 1) • elemMat K i0 i0 + ((θ b / b) ^ 2 - 1) • elemMat K mid mid +
          (b / θ b - 1) • elemMat K i2 i2 := by
    intro a b hb hrel
    have hθb : θ b ≠ 0 := fun h0 => hb (θ.injective (h0.trans (map_zero θ).symm))
    obtain ⟨w, hw, hwv⟩ := hW_mem a b hb hrel
    refine ⟨w * w, mul_mem hw hw, ?_⟩
    change w.val * w.val = _
    rw [hwv]
    simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one,
      Matrix.mul_smul, Matrix.smul_mul, elemMat_mul_elemMat_of_eq,
      elemMat_mul_elemMat_of_ne h0m, elemMat_mul_elemMat_of_ne h0m.symm,
      elemMat_mul_elemMat_of_ne hm2, elemMat_mul_elemMat_of_ne hm2.symm,
      elemMat_mul_elemMat_of_ne h02, elemMat_mul_elemMat_of_ne h02.symm,
      smul_zero, add_zero, sub_zero, smul_smul]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hb, hθb]; ring
  -- Apply hW_sq to (1, ε * r / (1 - r)) and (0, t0) and multiply!
  have h1mr : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
  let b1 : K := ε * r / (1 - r)
  have hb1_ne : b1 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by dsimp [ε]; exact pow_ne_zero _ (by norm_num)) hr_ne) h1mr
  have hθb1 : θ b1 = -ε / (1 - r) := by
    dsimp [b1]
    rw [map_div₀, map_mul, map_sub, map_one, hθr]
    have hθε : θ ε = ε := by dsimp [ε]; simp
    rw [hθε]; field_simp [hr_ne, h1mr]; ring
  have hrel1 : b1 + θ b1 + ε * (1 * θ 1) = 0 := by
    rw [hθb1, map_one, mul_one]; dsimp [b1]; field_simp [h1mr]; ring
  have hb1_ratio : b1 / θ b1 = -r := by
    rw [hθb1]; dsimp [b1]
    have hεne : ε ≠ 0 := by dsimp [ε]; exact pow_ne_zero _ (by norm_num)
    field_simp [h1mr, hεne]
  have hb1_inv_ratio : θ b1 / b1 = -r⁻¹ := by
    rw [hθb1]; dsimp [b1]
    have hεne : ε ≠ 0 := by dsimp [ε]; exact pow_ne_zero _ (by norm_num)
    field_simp [h1mr, hεne, hr_ne]
  obtain ⟨g1, hg1, hg1v⟩ := hW_sq 1 b1 hb1_ne hrel1
  rw [hb1_ratio, hb1_inv_ratio] at hg1v
  obtain ⟨t0, ht0_ne, ht0_skew⟩ := exists_skew_ne_zero hθ hθ_ne
  have hrel0 : t0 + θ t0 + ε * (0 * θ 0) = 0 := by rw [ht0_skew]; ring
  obtain ⟨g0, hg0, hg0v⟩ := hW_sq 0 t0 ht0_ne hrel0
  have ht0_ratio : t0 / θ t0 = -1 := by rw [ht0_skew]; field_simp [ht0_ne]
  have ht0_inv_ratio : θ t0 / t0 = -1 := by rw [ht0_skew]; field_simp [ht0_ne]
  rw [ht0_ratio, ht0_inv_ratio] at hg0v
  refine ⟨g1 * g0, mul_mem hg1 hg0, ?_⟩
  change g1.val * g0.val = _
  rw [hg1v, hg0v]
  simp only [mul_add, add_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
    elemMat_mul_elemMat_of_eq, elemMat_mul_elemMat_of_ne h0m, elemMat_mul_elemMat_of_ne h0m.symm,
    elemMat_mul_elemMat_of_ne hm2, elemMat_mul_elemMat_of_ne hm2.symm,
    elemMat_mul_elemMat_of_ne h02, elemMat_mul_elemMat_of_ne h02.symm,
    smul_zero, add_zero, smul_smul]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hr_ne]; ring

-- Every unitary scalar u • I_m (u^m = 1, u * θ u = 1) lies in ElemTwistedSL K m θ for m ≥ 3!
lemma scalar_mem_elemTwistedSL {K : Type*} [Field K] {m : ℕ} {θ : K ≃+* K}
    (hm : 3 ≤ m) (hθ : ∀ x, θ (θ x) = x) (hθ_ne : θ ≠ RingEquiv.refl K)
    {u : K} (hum : u ^ m = 1) (hunorm : u * θ u = 1) :
    (⟨u • (1 : Matrix (Fin m) (Fin m) K), by
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, hum]⟩ : SL K m) ∈
      ElemTwistedSL K m θ := by
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, zero_pow (by omega)] at hum; exact zero_ne_one hum
  -- Helper: build product ∏_{j ∈ S} H_{j, 0}(u) for any S ⊆ {j : Fin m | 1 ≤ j ∧ 2 * j + 1 < m}
  let i0 : Fin m := ⟨0, by omega⟩
  let i0' : Fin m := ⟨m - 1, by omega⟩
  have hprod : ∀ S : Finset (Fin m), (∀ j ∈ S, 1 ≤ j.val ∧ 2 * j.val + 1 < m) →
      ∃ g ∈ ElemTwistedSL K m θ,
        g.val = Matrix.diagonal (fun x : Fin m =>
          if x = i0 ∨ x = i0' then (u⁻¹) ^ S.card
          else if x ∈ S ∨ (⟨m - 1 - x.val, by omega⟩ : Fin m) ∈ S then u
          else 1) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      refine ⟨1, one_mem _, ?_⟩
      change (1 : Matrix (Fin m) (Fin m) K) = _
      ext x y
      simp only [Matrix.one_apply, Matrix.diagonal_apply, Finset.card_empty, pow_zero,
        Finset.notMem_empty, or_self, if_false]
      split_ifs <;> rfl
    | @insert j S hjS ih =>
      intro hS
      obtain ⟨g0, hg0, hg0v⟩ := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
      have hj : 1 ≤ j.val ∧ 2 * j.val + 1 < m := hS j (Finset.mem_insert_self j S)
      let j' : Fin m := ⟨m - 1 - j.val, by omega⟩
      have hji0 : j ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega
      have hji0m : j.val + i0.val + 1 ≠ m := by dsimp [i0]; omega
      have hj2 : 2 * j.val + 1 ≠ m := by omega
      have hi02 : 2 * i0.val + 1 ≠ m := by dsimp [i0]; omega
      obtain ⟨h, hh, hhv⟩ := H_pair_mem_elemTwistedSL (a' := j') (b' := i0')
        hji0 hji0m hj2 hi02 (by dsimp [j']; omega) (by dsimp [i0, i0']; omega) hunorm
      refine ⟨h * g0, mul_mem hh hg0, ?_⟩
      have hdiag_h : h.val = Matrix.diagonal (fun x : Fin m =>
          if x = i0 ∨ x = i0' then u⁻¹
          else if x = j ∨ x = j' then u
          else 1) := by
        rw [hhv]
        ext x y
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
          elemMat_apply, Matrix.diagonal_apply]
        have h1 : j ≠ j' := by intro he; have := congrArg Fin.val he; dsimp [j'] at this; omega
        have h2 : i0 ≠ i0' := by
          intro he; have := congrArg Fin.val he; dsimp [i0, i0'] at this; omega
        have h3 : j ≠ i0' := by intro he; have := congrArg Fin.val he; dsimp [i0'] at this; omega
        have h4 : j' ≠ i0 := by intro he; have := congrArg Fin.val he; dsimp [j', i0] at this; omega
        have h5 : j' ≠ i0' := by
          intro he; have := congrArg Fin.val he; dsimp [j', i0'] at this; omega
        by_cases hxy : x = y
        · subst hxy
          by_cases hx0 : x = i0
          · rw [hx0]; simp [hji0, h4, h2, h2.symm]
          · by_cases hx0' : x = i0'
            · rw [hx0']; simp [h3, h5, h2, h2.symm]
            · by_cases hxj : x = j
              · rw [hxj]; simp [h1, h1.symm, hji0, hji0.symm, h3, h3.symm]
              · by_cases hxj' : x = j'
                · rw [hxj']; simp [h1, h1.symm, h4, h4.symm, h5, h5.symm]
                · simp [hx0, hx0', hxj, hxj', Ne.symm hx0, Ne.symm hx0', Ne.symm hxj, Ne.symm hxj']
        · simp [hxy, show ∀ p : Fin m, ¬(p = x ∧ p = y) from
            fun p ⟨hp1, hp2⟩ => hxy (hp1.symm.trans hp2)]
      change h.val * g0.val = _
      rw [hdiag_h, hg0v, Matrix.diagonal_mul_diagonal, Finset.card_insert_of_notMem hjS]
      congr 1; funext x
      have hj'_not_S : j' ∉ S := by
        intro hmem; have := (hS j' (Finset.mem_insert_of_mem hmem)).2; dsimp [j'] at this; omega
      have hrev_j : (⟨m - 1 - j.val, by omega⟩ : Fin m) = j' := rfl
      have hrev_j' : (⟨m - 1 - j'.val, by omega⟩ : Fin m) = j := by ext; dsimp [j']; omega
      by_cases hx0 : x = i0 ∨ x = i0'
      · simp [hx0, pow_succ']
      · simp only [hx0, ↓reduceIte]
        by_cases hxj : x = j ∨ x = j'
        · rcases hxj with rfl | rfl
          · simp [hjS, hrev_j, hj'_not_S]
          · simp [hj'_not_S, hrev_j', hjS]
        · have hx1 : x ≠ j := fun h => hxj (Or.inl h)
          have hx2 : x ≠ j' := fun h => hxj (Or.inr h)
          have hrev_ne : (⟨m - 1 - x.val, by omega⟩ : Fin m) ≠ j := by
            intro h; apply hx2; ext; have := congrArg Fin.val h; dsimp [j'] at this ⊢; omega
          simp [hx1, hx2, hrev_ne]
  -- Split on parity of m
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- Even m = 2 * k (k ≥ 2): use D_0(u^k) * ∏_{j=1}^{k-1} H_{j,0}(u)
    have hk2 : 2 ≤ k := by omega
    let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m => 1 ≤ j.val ∧ 2 * j.val + 1 < m
    obtain ⟨gP, hgP, hgPv⟩ := hprod S (fun j hj => (Finset.mem_filter.mp hj).2)
    have hScard : S.card = k - 1 := by
      let f : Fin (k - 1) → S := fun r =>
        ⟨⟨r.val + 1, by have := r.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
            by have := r.isLt; dsimp only; omega⟩⟩
      have hfbij : Function.Bijective f := by
        constructor
        · intro a b hab; ext
          have := congrArg (fun z : S => z.val.val) hab; dsimp [f] at this; omega
        · rintro ⟨j, hj⟩
          have hjb := (Finset.mem_filter.mp hj).2
          refine ⟨⟨j.val - 1, by omega⟩, Subtype.ext (Fin.ext (by dsimp [f]; omega))⟩
      have hcard := Fintype.card_of_bijective hfbij
      simpa using hcard.symm
    -- Build D_0(v) for v = u^k (note v^2 = 1 so v ∈ {1, -1} and θ v = v!)
    let v : K := u ^ k
    have hv2 : v ^ 2 = 1 := by dsimp [v]; rw [← pow_mul, show k * 2 = m by omega, hum]
    have hv_ne : v ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at hv2; exact zero_ne_one hv2
    have hθv : θ v = v := by rcases sq_eq_one_iff.mp hv2 with h | h <;> simp [h]
    have hv_inv : v⁻¹ = v := inv_eq_of_mul_eq_one_right (by simpa [sq] using hv2)
    have hi0_ne : i0 ≠ i0' := by intro h; have := congrArg Fin.val h; dsimp [i0, i0'] at this; omega
    let X01 : K → SL K m := fun t => ⟨1 + t • elemMat K i0 i0', det_one_add_smul_elemMat hi0_ne t⟩
    let X10 : K → SL K m := fun t =>
      ⟨1 + t • elemMat K i0' i0, det_one_add_smul_elemMat hi0_ne.symm t⟩
    have hX01_mem : ∀ t : K, θ t = t → X01 t ∈ ElemTwistedSL K m θ := fun t ht => by
      refine Subgroup.subset_closure
        (Or.inl ⟨i0, i0', t, hi0_ne, by dsimp [i0, i0']; omega, ?_, rfl⟩)
      rw [hk, ← two_mul, pow_mul, show (-1 : K) ^ 2 = 1 by norm_num, one_pow, one_mul, ht]
    have hX10_mem : ∀ t : K, θ t = t → X10 t ∈ ElemTwistedSL K m θ := fun t ht => by
      refine Subgroup.subset_closure
        (Or.inl ⟨i0', i0, t, hi0_ne.symm, by dsimp [i0, i0']; omega, ?_, rfl⟩)
      rw [hk, ← two_mul, pow_mul, show (-1 : K) ^ 2 = 1 by norm_num, one_pow, one_mul, ht]
    let WI : K → SL K m := fun t => X01 t * X10 (-t⁻¹) * X01 t
    have hWI_mem : ∀ t : K, θ t = t → WI t ∈ ElemTwistedSL K m θ := fun t ht =>
      mul_mem (mul_mem (hX01_mem t ht) (hX10_mem (-t⁻¹) (by simp [ht]))) (hX01_mem t ht)
    have hD0_mem : WI v * WI (-1) ∈ ElemTwistedSL K m θ :=
      mul_mem (hWI_mem v hθv) (hWI_mem (-1) (by simp))
    have hD0_val : (WI v * WI (-1)).val =
        Matrix.diagonal (fun x : Fin m => if x = i0 ∨ x = i0' then v else 1) := by
      have hWI_v : ∀ {t : K}, t ≠ 0 →
          (WI t).val = 1 - elemMat K i0 i0 - elemMat K i0' i0' +
            t • elemMat K i0 i0' + (-t⁻¹) • elemMat K i0' i0 := by
        intro t ht
        change (1 + t • elemMat K i0 i0') * (1 + (-t⁻¹) • elemMat K i0' i0) *
            (1 + t • elemMat K i0 i0') = _
        simp only [mul_add, add_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
          elemMat_mul_elemMat_of_eq, elemMat_mul_elemMat_of_ne hi0_ne.symm,
          smul_zero, add_zero, smul_smul]
        ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [ht]; ring
      change (WI v).val * (WI (-1)).val = _
      rw [hWI_v hv_ne, hWI_v (by norm_num : (-1 : K) ≠ 0)]
      simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one,
        Matrix.mul_smul, Matrix.smul_mul, elemMat_mul_elemMat_of_eq,
        elemMat_mul_elemMat_of_ne hi0_ne, elemMat_mul_elemMat_of_ne hi0_ne.symm,
        smul_zero, add_zero, sub_zero, smul_smul]
      ext x y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, elemMat_apply, Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy
        by_cases hx0 : x = i0
        · rw [hx0]; simp [hi0_ne, hi0_ne.symm]
        · by_cases hx0' : x = i0'
          · rw [hx0']; simp [hi0_ne, hi0_ne.symm, hv_inv]
          · simp [hx0, hx0', Ne.symm hx0, Ne.symm hx0']
      · simp [hxy, show ∀ p : Fin m, ¬(p = x ∧ p = y) from fun p ⟨h1, h2⟩ => hxy (h1.symm.trans h2)]
    have heq : (⟨u • (1 : Matrix (Fin m) (Fin m) K), by
        rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, hum]⟩ : SL K m) =
        (WI v * WI (-1)) * gP := by
      apply Subtype.ext
      change u • (1 : Matrix (Fin m) (Fin m) K) = (WI v * WI (-1)).val * gP.val
      rw [hD0_val, hgPv, Matrix.diagonal_mul_diagonal, hScard]
      ext x y
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, mul_one]
        by_cases hx0 : x = i0 ∨ x = i0'
        · rw [if_pos hx0, if_pos hx0]
          dsimp [v]
          have hpow : u ^ k * (u⁻¹) ^ (k - 1) = u := by
            rw [inv_pow]
            have : u ^ k = u * u ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            rw [this, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu_ne), mul_one]
          exact hpow.symm
        · rw [if_neg hx0, if_neg hx0, one_mul]
          have hxS : x ∈ S ∨ (⟨m - 1 - x.val, by omega⟩ : Fin m) ∈ S := by
            have hxlt := x.isLt
            have h1 : x.val ≠ 0 := fun h => hx0 (Or.inl (Fin.ext h))
            have h2 : x.val ≠ m - 1 := fun h => hx0 (Or.inr (Fin.ext h))
            by_cases hlt : 2 * x.val + 1 < m
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hlt⟩)
            · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by dsimp only; omega, by dsimp only; omega⟩)
          rw [if_pos hxS]
      · simp [hxy]
    rw [heq]; exact mul_mem hD0_mem hgP
  · -- Odd m = 2 * k + 1 (k ≥ 1): use SU3_diag(u^k) * ∏_{j=1}^{k-1} H_{j,0}(u)
    have hk1 : 1 ≤ k := by omega
    subst hk
    let S : Finset (Fin (2 * k + 1)) :=
      Finset.univ.filter fun j : Fin (2 * k + 1) => 1 ≤ j.val ∧ 2 * j.val + 1 < 2 * k + 1
    obtain ⟨gP, hgP, hgPv⟩ := hprod S (fun j hj => (Finset.mem_filter.mp hj).2)
    have hScard : S.card = k - 1 := by
      let f : Fin (k - 1) → S := fun r =>
        ⟨⟨r.val + 1, by have := r.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
            by have := r.isLt; dsimp only; omega⟩⟩
      have hfbij : Function.Bijective f := by
        constructor
        · intro a b hab; ext
          have := congrArg (fun z : S => z.val.val) hab; dsimp [f] at this; omega
        · rintro ⟨j, hj⟩
          have hjb := (Finset.mem_filter.mp hj).2
          refine ⟨⟨j.val - 1, by omega⟩, Subtype.ext (Fin.ext (by dsimp [f]; omega))⟩
      have hcard := Fintype.card_of_bijective hfbij
      simpa using hcard.symm
    let r : K := u ^ k
    have hr : r * θ r = 1 := by
      dsimp [r]; rw [map_pow, ← mul_pow, hunorm, one_pow]
    obtain ⟨gSU, hgSU, hgSUv⟩ := SU3_diag_mem_elemTwistedSL hk1 hθ hθ_ne hr
    let mid : Fin (2 * k + 1) := ⟨k, by omega⟩
    have hi0_eq : (⟨0, by omega⟩ : Fin (2 * k + 1)) = i0 := rfl
    have hmid_eq : (⟨k, by omega⟩ : Fin (2 * k + 1)) = mid := rfl
    have hi0'_eq : (⟨2 * k, by omega⟩ : Fin (2 * k + 1)) = i0' := Fin.ext (by dsimp [i0'])
    have hdiag_SU : gSU.val = Matrix.diagonal (fun x : Fin (2 * k + 1) =>
        if x = i0 ∨ x = i0' then r else if x = mid then (r ^ 2)⁻¹ else 1) := by
      rw [hgSUv, hi0_eq, hmid_eq, hi0'_eq]
      ext x y
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        elemMat_apply, Matrix.diagonal_apply]
      have h0m : i0 ≠ mid := by intro h; have := congrArg Fin.val h; dsimp [i0, mid] at this; omega
      have h00' : i0 ≠ i0' := by intro h; have := congrArg Fin.val h; dsimp [i0, i0'] at this; omega
      have hm0' : mid ≠ i0' := by
        intro h; have := congrArg Fin.val h; dsimp [mid, i0'] at this; omega
      by_cases hxy : x = y
      · subst hxy
        by_cases hx0 : x = i0
        · rw [hx0]; simp [h0m.symm, h00'.symm]
        · by_cases hx0' : x = i0'
          · rw [hx0']; simp [h00', h00'.symm, hm0']
          · by_cases hxm : x = mid
            · rw [hxm]; simp [h0m, h0m.symm, hm0', hm0'.symm]
            · simp [hx0, hx0', hxm, Ne.symm hx0, Ne.symm hx0', Ne.symm hxm]
      · simp [hxy, show ∀ p : Fin (2 * k + 1), ¬(p = x ∧ p = y) from
          fun p ⟨h1, h2⟩ => hxy (h1.symm.trans h2)]
    have heq : (⟨u • (1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) K), by
        rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, hum]⟩ :
        SL K (2 * k + 1)) = gSU * gP := by
      apply Subtype.ext
      change u • (1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) K) = gSU.val * gP.val
      rw [hdiag_SU, hgPv, Matrix.diagonal_mul_diagonal, hScard]
      ext x y
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, mul_one]
        by_cases hx0 : x = i0 ∨ x = i0'
        · rw [if_pos hx0, if_pos hx0]
          dsimp [r]
          have hpow : u ^ k * (u⁻¹) ^ (k - 1) = u := by
            rw [inv_pow]
            have : u ^ k = u * u ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk1]
            rw [this, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu_ne), mul_one]
          exact hpow.symm
        · rw [if_neg hx0, if_neg hx0]
          by_cases hxm : x = mid
          · rw [hxm]
            have hm_not : mid ∉ S := by
              intro h; have := (Finset.mem_filter.mp h).2.2; dsimp [mid] at this; omega
            have hrev_m : (⟨2 * k + 1 - 1 - mid.val, by omega⟩ : Fin (2 * k + 1)) = mid := by
              ext; dsimp [mid]; omega
            rw [if_pos rfl, hrev_m, if_neg (by simp [hm_not]), mul_one]
            dsimp [r]
            rw [← pow_mul]
            have h1 : u ^ (k * 2) * u = 1 := by
              rw [← pow_succ, show k * 2 + 1 = 2 * k + 1 by omega, hum]
            exact (inv_eq_of_mul_eq_one_right h1).symm
          · rw [if_neg hxm, one_mul]
            have hxS : x ∈ S ∨ (⟨2 * k + 1 - 1 - x.val, by omega⟩ : Fin (2 * k + 1)) ∈ S := by
              have hxlt := x.isLt
              have h1 : x.val ≠ 0 := fun h => hx0 (Or.inl (Fin.ext h))
              have h2 : x.val ≠ 2 * k := fun h => hx0 (Or.inr (Fin.ext (by dsimp [i0']; omega)))
              have h3 : x.val ≠ k := fun h => hxm (Fin.ext h)
              by_cases hlt : 2 * x.val + 1 < 2 * k + 1
              · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hlt⟩)
              · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by dsimp only; omega, by dsimp only; omega⟩)
            rw [if_pos hxS]
      · simp [hxy]
    rw [heq]; exact mul_mem hgSU hgP

-- Any matrix in SL K m (m ≥ 3) commuting up to scalars with ElemTwistedSL K m θ is scalar!
lemma unitary_scalar_of_comm_up_to_scalar {K : Type*} [Field K] {m : ℕ} {θ : K ≃+* K}
    (hm : 3 ≤ m) (hθ : ∀ x, θ (θ x) = x) (hθ_ne : θ ≠ RingEquiv.refl K)
    (g : SL K m)
    (hcomm : ∀ u ∈ ElemTwistedSL K m θ, ∃ c : K, g.val * u.val = c • (u.val * g.val)) :
    g ∈ Z_d K m m := by
  have hAB : g.val * (g⁻¹ : SL K m).val = 1 := SL_mul_inv_val g
  have hBA : (g⁻¹ : SL K m).val * g.val = 1 := SL_inv_mul_val g
  -- Pick non-zero tI for Type I generators: tI = 1 if m even, skew t0 if m odd
  have htI_ex : ∃ tI : K, tI ≠ 0 ∧ (-1 : K) ^ m * θ tI = tI := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [hk, ← two_mul, pow_mul, show (-1 : K) ^ 2 = 1 by norm_num, one_pow, map_one, one_mul]
    · obtain ⟨t0, ht0, hskew⟩ := exists_skew_ne_zero hθ hθ_ne
      refine ⟨t0, ht0, ?_⟩
      rw [hk, pow_succ, pow_mul, show (-1 : K) ^ 2 = 1 by norm_num, one_pow, one_mul, hskew]
      ring
  obtain ⟨tI, htI_ne, htI_sign⟩ := htI_ex
  -- Type I: g commutes with E_{i, i'} for every i with 2*i + 1 ≠ m
  have hcomm_I : ∀ (i i' : Fin m), i ≠ i' → i.val + i'.val + 1 = m →
      g.val * elemMat K i i' = elemMat K i i' * g.val := by
    intro i i' hii' him
    let u : SL K m := ⟨1 + tI • elemMat K i i', det_one_add_smul_elemMat hii' tI⟩
    have hu : u ∈ ElemTwistedSL K m θ :=
      Subgroup.subset_closure (Or.inl ⟨i, i', tI, hii', him, htI_sign, rfl⟩)
    obtain ⟨c, hc⟩ := hcomm u hu
    have hN2 : (tI • elemMat K i i') * (tI • elemMat K i i') = 0 := by
      simp [elemMat_mul_elemMat_of_ne hii'.symm]
    have hNne : tI • elemMat K i i' ≠ 0 := by
      intro h0
      rcases smul_eq_zero.mp h0 with h | h
      · exact htI_ne h
      · exact elemMat_ne_zero i i' h
    have h1 := (unipotent_comm_of_sq_zero hAB hBA hN2 hNne hc).2
    rw [Matrix.mul_smul, Matrix.smul_mul] at h1
    have h2 := congrArg (fun M => tI⁻¹ • M) h1
    simpa [smul_smul, inv_mul_cancel₀ htI_ne] using h2
  -- From Type I: g.val is strictly diagonal AND g.val i i = g.val i' i' for all i ≠ i'
  have hdiag : ∀ x y : Fin m, x ≠ y → g.val x y = 0 := by
    intro x y hxy
    by_cases hy2 : 2 * y.val + 1 ≠ m
    · let y' : Fin m := ⟨m - 1 - y.val, by omega⟩
      have hyy' : y ≠ y' := by
        intro h; apply hy2; have := congrArg Fin.val h; dsimp [y'] at this; omega
      have hcomm1 := congr_fun (congr_fun (hcomm_I y y' hyy' (by dsimp [y']; omega)) x) y'
      simp only [Matrix.mul_apply, elemMat_apply] at hcomm1
      rw [Finset.sum_eq_single y, Finset.sum_eq_single y'] at hcomm1
      · simp [Ne.symm hxy] at hcomm1; exact hcomm1
      · intro z _ hz; simp [hz.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hz; simp [hz.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hy2
      have hx2 : 2 * x.val + 1 ≠ m := by intro h; apply hxy; ext; omega
      let x' : Fin m := ⟨m - 1 - x.val, by omega⟩
      have hxx' : x' ≠ x := by
        intro h; apply hx2; have := congrArg Fin.val h; dsimp [x'] at this; omega
      have hcomm1 := congr_fun (congr_fun (hcomm_I x' x hxx' (by dsimp [x']; omega)) x') y
      simp only [Matrix.mul_apply, elemMat_apply] at hcomm1
      rw [Finset.sum_eq_single x', Finset.sum_eq_single x] at hcomm1
      · simp [hxy] at hcomm1; exact hcomm1.symm
      · intro z _ hz; simp [hz.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hz; simp [hz.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hdual : ∀ (i i' : Fin m), i ≠ i' → i.val + i'.val + 1 = m → g.val i i = g.val i' i' := by
    intro i i' hii' him
    have hcomm1 := congr_fun (congr_fun (hcomm_I i i' hii' him) i) i'
    simp only [Matrix.mul_apply, elemMat_apply] at hcomm1
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i'] at hcomm1
    · simpa using hcomm1
    · intro z _ hz; simp [hz.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz; simp [hz.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Type IIa: for any a ≠ b with a + b + 1 ≠ m, 2a + 1 ≠ m, 2b + 1 ≠ m: g.val a a = g.val b b
  have hIIa : ∀ (a b : Fin m), a ≠ b → a.val + b.val + 1 ≠ m →
      2 * a.val + 1 ≠ m → 2 * b.val + 1 ≠ m → g.val a a = g.val b b := by
    intro a b hab habm ha2 hb2
    let a' : Fin m := ⟨m - 1 - a.val, by omega⟩
    let b' : Fin m := ⟨m - 1 - b.val, by omega⟩
    have ha'b' : b' ≠ a' := by
      intro h; apply hab; ext; have := congrArg Fin.val h; dsimp [a', b'] at this; omega
    have hbb' : b ≠ b' := by
      intro h; apply hb2; have := congrArg Fin.val h; dsimp [b'] at this; omega
    have ha'a : a' ≠ a := by
      intro h; apply ha2; have := congrArg Fin.val h; dsimp [a'] at this; omega
    have hb'a : b' ≠ a := by
      intro h; apply habm; have := congrArg Fin.val h; dsimp [b'] at this; omega
    set s : K := (-1 : K) ^ (a.val + b.val + 1)
    let N : Matrix (Fin m) (Fin m) K := elemMat K a b + s • elemMat K b' a'
    let u : SL K m := ⟨1 + N, by
      have : 1 + N = 1 + (1 : K) • elemMat K a b + s • elemMat K b' a' := by
        simp [N, add_assoc]
      rw [this]; exact det_add_two_elemMat_diag hab ha'b' hbb' 1 s⟩
    have hu : u ∈ ElemTwistedSL K m θ := by
      refine Subgroup.subset_closure (Or.inr (Or.inl ⟨a, b, b', a', 1, hab, habm, ha2, hb2,
        by dsimp [b']; omega, by dsimp [a']; omega, ?_⟩))
      change 1 + N = _
      simp [N, s, add_assoc]
    obtain ⟨c, hc⟩ := hcomm u hu
    have hN2 : N * N = 0 := by
      dsimp [N]
      simp [mul_add, add_mul,
        elemMat_mul_elemMat_of_ne hab.symm, elemMat_mul_elemMat_of_ne hbb',
        elemMat_mul_elemMat_of_ne ha'a, elemMat_mul_elemMat_of_ne ha'b'.symm]
    have hNne : N ≠ 0 := by
      intro h0
      have := congr_fun (congr_fun h0 a) b
      simp [N, elemMat_apply, hb'a] at this
    have hcommN := (unipotent_comm_of_sq_zero hAB hBA hN2 hNne hc).2
    have hent := congr_fun (congr_fun hcommN a) b
    simp only [Matrix.mul_apply] at hent
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b] at hent
    · simp [N, elemMat_apply, hb'a] at hent; exact hent
    · intro z _ hz; rw [hdiag z b hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz; rw [hdiag a z hz.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Finally, show g.val x x = g.val i0 i0 for all x : Fin m
  let i0 : Fin m := ⟨0, by omega⟩
  have hdiag_eq : ∀ x : Fin m, g.val x x = g.val i0 i0 := by
    intro x
    by_cases hx0 : x = i0
    · rw [hx0]
    · by_cases hx0' : x.val + i0.val + 1 = m
      · exact (hdual i0 x (Ne.symm hx0) (by omega)).symm
      · by_cases hx2 : 2 * x.val + 1 ≠ m
        · exact (hIIa i0 x (Ne.symm hx0) (by dsimp [i0] at hx0' ⊢; omega)
            (by dsimp [i0]; omega) hx2).symm
        · -- Odd m = 2*k + 1 and x = mid: use Type IIb generator with a = 1!
          push Not at hx2
          obtain ⟨y, hy⟩ := exists_trace_ne_zero hθ_ne
          set tr : K := y + θ y
          have hθtr : θ tr = tr := by dsimp [tr]; rw [map_add, hθ, add_comm]
          let b : K := (-(-1 : K) ^ x.val / tr) * y
          have hb_rel : (-1 : K) ^ i0.val * (b + θ b) + (-1 : K) ^ x.val * (1 * θ 1) = 0 := by
            have hθb : θ b = (-(-1 : K) ^ x.val / tr) * θ y := by
              dsimp [b]; rw [map_mul, map_div₀, map_neg, map_pow, map_neg, map_one, hθtr]
            rw [hθb, map_one, mul_one]
            dsimp [i0, b]
            have hadd : -(-1 : K) ^ x.val / tr * y + -(-1 : K) ^ x.val / tr * θ y =
                -(-1 : K) ^ x.val / tr * tr := by dsimp [tr]; ring
            rw [pow_zero, one_mul, hadd, div_mul_cancel₀ _ hy]
            ring
          let i0' : Fin m := ⟨m - 1, by omega⟩
          have h0x : i0 ≠ x := Ne.symm hx0
          have hx0'ne : x ≠ i0' := by
            intro h; have := congrArg Fin.val h; dsimp [i0'] at this; omega
          have h00' : i0 ≠ i0' := by
            intro h; have := congrArg Fin.val h; dsimp [i0, i0'] at this; omega
          set c0 : K := (-1 : K) ^ (i0.val + x.val + 1)
          let N : Matrix (Fin m) (Fin m) K :=
            elemMat K i0 x + c0 • elemMat K x i0' + b • elemMat K i0 i0'
          let u : SL K m := ⟨1 + N, by
            have : 1 + N = 1 + (1 : K) • elemMat K i0 x + c0 • elemMat K x i0' +
                b • elemMat K i0 i0' := by simp [N, add_assoc]
            rw [this]; exact det_typeIIb_gen h0x hx0'ne h00' 1 c0 b⟩
          have hu : u ∈ ElemTwistedSL K m θ := by
            refine Subgroup.subset_closure (Or.inr (Or.inr ⟨i0, x, i0', 1, b, hx2, h0x,
              by dsimp [i0, i0']; omega, hb_rel, ?_⟩))
            change 1 + N = _
            simp [N, c0, add_assoc]
          obtain ⟨c, hc⟩ := hcomm u hu
          have hN2 : N * N = c0 • elemMat K i0 i0' := by
            dsimp [N]
            simp [mul_add, add_mul,
              elemMat_mul_elemMat_of_eq, elemMat_mul_elemMat_of_ne h0x.symm,
              elemMat_mul_elemMat_of_ne hx0'ne.symm, elemMat_mul_elemMat_of_ne h00'.symm]
          have hN3 : N * N * N = 0 := by
            rw [hN2]; dsimp [N]
            simp [mul_add,
              elemMat_mul_elemMat_of_ne h00'.symm, elemMat_mul_elemMat_of_ne hx0'ne.symm]
          have hN2ne : N * N ≠ 0 := by
            rw [hN2]; intro h0
            rcases smul_eq_zero.mp h0 with h | h
            · exact (pow_ne_zero _ (by norm_num : (-1 : K) ≠ 0)) h
            · exact elemMat_ne_zero i0 i0' h
          have hcommN := (unipotent_comm_of_cube_zero hAB hBA hN3 hN2ne hc).2
          have hent := congr_fun (congr_fun hcommN i0) x
          simp only [Matrix.mul_apply] at hent
          rw [Finset.sum_eq_single i0, Finset.sum_eq_single x] at hent
          · simp [N, elemMat_apply, h0x.symm, hx0'ne.symm] at hent
            exact hent.symm
          · intro z _ hz; rw [hdiag z x hz, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro z _ hz; rw [hdiag i0 z hz.symm, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
  let lam0 : K := g.val i0 i0
  have hglam : g.val = lam0 • (1 : Matrix (Fin m) (Fin m) K) := by
    ext x y
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp [lam0, hdiag_eq x]
    · simp [hxy, hdiag x y hxy]
  have hdet : lam0 ^ m = 1 := by
    have := g.prop
    rw [hglam, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at this
    exact this
  exact (mem_Z_d_iff (by omega) g).mpr ⟨lam0, hdet, hglam⟩

-- Center cardinality of H.map (mk' (Z_d K m d)) for any ElemTwistedSL ≤ H ≤ FullFixedSL
lemma center_card_twisted_quot_mul_gcd {K : Type*} [Field K] {m d : ℕ} {θ : K ≃+* K}
    (hm : 3 ≤ m) (hd : 0 < d) (hdm : d ∣ m) (hθ : ∀ x, θ (θ x) = x)
    (hθ_ne : θ ≠ RingEquiv.refl K)
    {H : Subgroup (SL K m)} (hH_lo : ElemTwistedSL K m θ ≤ H) (hH_hi : H ≤ FullFixedSL K m θ) :
    Nat.card (Subgroup.center (H.map (QuotientGroup.mk' (Z_d K m d)))) *
        Nat.gcd d (unitaryRootsCount K θ m) = unitaryRootsCount K θ m := by
  -- Pass to H ⧸ N_d via mapMkEquivQuot
  let Nd : Subgroup H := (Z_d K m d).subgroupOf H
  let Nm : Subgroup H := (Z_d K m m).subgroupOf H
  have hcard_eq : Nat.card (Subgroup.center (H.map (QuotientGroup.mk' (Z_d K m d)))) =
      Nat.card (Subgroup.center (H ⧸ Nd)) :=
    center_card_eq_of_mulEquiv (mapMkEquivQuot (Z_d K m d) H)
  rw [hcard_eq]
  -- Show Subgroup.center (H ⧸ Nd) = Nm.map (QuotientGroup.mk' Nd)
  have hcenter : Subgroup.center (H ⧸ Nd) = Nm.map (QuotientGroup.mk' Nd) := by
    apply le_antisymm
    · intro q hq
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hg_Nm : g ∈ Nm := by
        rw [Subgroup.mem_subgroupOf]
        apply unitary_scalar_of_comm_up_to_scalar hm hθ hθ_ne g.val
        intro u hu
        let uH : H := ⟨u, hH_lo hu⟩
        have hcomm : QuotientGroup.mk (uH * g) = (QuotientGroup.mk (g * uH) : H ⧸ Nd) := by
          have := (Subgroup.mem_center_iff.mp hq) (QuotientGroup.mk uH)
          simpa [QuotientGroup.mk_mul] using this
        have hmem : (uH * g)⁻¹ * (g * uH) ∈ Nd := by
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hcomm,
            inv_mul_cancel]
        obtain ⟨c, _, hc⟩ := (mem_Z_d_iff hd _).mp hmem
        change ((uH * g)⁻¹ * (g * uH)).val.val = c • 1 at hc
        refine ⟨c, ?_⟩
        have h1 : (g * uH).val.val = (uH * g).val.val * ((uH * g)⁻¹ * (g * uH)).val.val := by
          have : g * uH = (uH * g) * ((uH * g)⁻¹ * (g * uH)) := by group
          exact congrArg (fun x : H => x.val.val) this
        rw [hc, Matrix.mul_smul, mul_one] at h1
        simpa [Matrix.SpecialLinearGroup.coe_mul, uH] using h1
      exact ⟨g, hg_Nm, rfl⟩
    · rintro q ⟨g, hg, rfl⟩
      obtain ⟨u, _, hgu⟩ := (mem_Z_d_iff (by omega) g.val).mp hg
      rw [Subgroup.mem_center_iff]
      intro y
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
      change QuotientGroup.mk h * QuotientGroup.mk g = QuotientGroup.mk g * QuotientGroup.mk h
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      congr 1
      apply Subtype.ext; apply Subtype.ext
      change h.val.val * g.val.val = g.val.val * h.val.val
      rw [hgu, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  rw [hcenter]
  -- Nm.map (mk' Nd) ≃* Nm ⧸ Nd.subgroupOf Nm
  have h1 : Nat.card (Nm.map (QuotientGroup.mk' Nd)) = Nat.card (Nm ⧸ Nd.subgroupOf Nm) :=
    Nat.card_congr (mapMkEquivQuot Nd Nm).toEquiv
  rw [h1]
  -- Isomorphism Nm ≃* unitaryRootSubgroup K θ m mapping Nd.subgroupOf Nm to Ud
  let U := unitaryRootSubgroup K θ m
  let Ud : Subgroup U :=
    { carrier := {x | x ^ d = 1}
      one_mem' := one_pow d
      mul_mem' := fun {a b} ha hb => by change (a * b) ^ d = 1; rw [mul_pow, ha, hb, one_mul]
      inv_mem' := fun {a} ha => by change a⁻¹ ^ d = 1; rw [inv_pow, ha, inv_one] }
  let φ : U →* Nm :=
    { toFun := fun u =>
        ⟨⟨⟨(u.val : K) • 1, by
            rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, u.prop.1]⟩,
          hH_lo (scalar_mem_elemTwistedSL hm hθ hθ_ne u.prop.1 u.prop.2)⟩,
          (mem_Z_d_iff (by omega) _).mpr ⟨(u.val : K), u.prop.1, rfl⟩⟩
      map_one' := by apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; simp
      map_mul' := fun a b => by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        change ((a.val : K) * (b.val : K)) • (1 : Matrix (Fin m) (Fin m) K) =
          ((a.val : K) • 1) * ((b.val : K) • 1)
        rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_comm] }
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro a b hab
      have hv := congrArg (fun z : Nm => z.val.val.val) hab
      apply Subtype.ext; apply Units.ext
      exact smul_one_inj (by omega) hv
    · intro g
      obtain ⟨u, hum, hunorm, hgu⟩ :=
        (mem_subgroupOf_Z_d_of_le_fullFixedSL (by omega) (by omega) hH_hi g.val).mp g.prop
      have hne : u ≠ 0 := by intro h0; rw [h0, zero_pow (by omega)] at hum; exact zero_ne_one hum
      refine ⟨⟨Units.mk0 u hne, hum, hunorm⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      exact hgu.symm
  let eU : U ≃* Nm := MulEquiv.ofBijective φ hφ_bij
  have hmap_Ud : Ud.map eU.toMonoidHom = Nd.subgroupOf Nm := by
    ext g
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨u, hu, rfl⟩
      change (eU u).val.val ∈ Z_d K m d
      rw [mem_Z_d_iff hd]
      refine ⟨(u.val : K), ?_, rfl⟩
      have := congrArg (fun z : U => (z.val : K)) hu
      simpa using this
    · intro hg
      obtain ⟨u, hud, hunorm, hgu⟩ :=
        (mem_subgroupOf_Z_d_of_le_fullFixedSL (by omega) hd hH_hi g.val).mp hg
      have hum : u ^ m = 1 := by obtain ⟨t, ht⟩ := hdm; rw [ht, pow_mul, hud, one_pow]
      have hne : u ≠ 0 := by
        intro h0; rw [h0, zero_pow (Nat.ne_of_gt hd)] at hud; exact zero_ne_one hud
      refine ⟨⟨Units.mk0 u hne, hum, hunorm⟩, ?_, ?_⟩
      · change (⟨Units.mk0 u hne, hum, hunorm⟩ : U) ^ d = 1
        apply Subtype.ext; apply Units.ext; simpa using hud
      · apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; exact hgu.symm
  have hq_eq : Nat.card (Nm ⧸ Nd.subgroupOf Nm) = Nat.card (U ⧸ Ud) :=
    (Nat.card_congr (QuotientGroup.congr Ud (Nd.subgroupOf Nm) eU hmap_Ud).toEquiv).symm
  rw [hq_eq]
  have hUd_card : Nat.card Ud = Nat.gcd d (unitaryRootsCount K θ m) :=
    (unitaryRootSubgroup_card_dvd (by omega) hd hdm).1
  have hU_card : Nat.card U = unitaryRootsCount K θ m :=
    Nat.card_congr (unitaryRootSubgroup_equiv (by omega))
  rw [← hUd_card, ← hU_card]
  exact Subgroup.card_eq_card_quotient_mul_card_subgroup Ud |>.symm

lemma part4_field_iff_subgroup {K : Type*} [Field K] {m d₁ d₂ : ℕ} {θ : K ≃+* K}
    (hm : 3 ≤ m) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₁m : d₁ ∣ m) (hd₂m : d₂ ∣ m)
    (hθ : ∀ x, θ (θ x) = x) (hθ_ne : θ ≠ RingEquiv.refl K)
    {H : Subgroup (SL K m)} (hH_lo : ElemTwistedSL K m θ ≤ H) (hH_hi : H ≤ FullFixedSL K m θ) :
    Nonempty (H.map (QuotientGroup.mk' (Z_d K m d₁)) ≃*
      H.map (QuotientGroup.mk' (Z_d K m d₂))) ↔
      Nat.gcd d₁ (unitaryRootsCount K θ m) = Nat.gcd d₂ (unitaryRootsCount K θ m) := by
  constructor
  · rintro ⟨e⟩
    have hc := center_card_eq_of_mulEquiv e
    have h1 := center_card_twisted_quot_mul_gcd hm hd₁ hd₁m hθ hθ_ne hH_lo hH_hi
    have h2 := center_card_twisted_quot_mul_gcd hm hd₂ hd₂m hθ hθ_ne hH_lo hH_hi
    rw [hc] at h1
    have hM_pos : 0 < unitaryRootsCount K θ m := by
      have he := unitaryRootSubgroup_equiv (K := K) (θ := θ) (m := m) (by omega)
      rw [unitaryRootsCount, ← Nat.card_congr he]
      have : Finite (unitaryRootSubgroup K θ m) := unitaryRootSubgroup_finite (by omega)
      have : Nonempty (unitaryRootSubgroup K θ m) := ⟨1⟩
      exact Nat.card_pos
    have hc_pos : 0 < Nat.card (Subgroup.center (H.map (QuotientGroup.mk' (Z_d K m d₂)))) := by
      by_contra h0; push Not at h0
      have : Nat.card (Subgroup.center (H.map (QuotientGroup.mk' (Z_d K m d₂)))) = 0 :=
        Nat.eq_zero_of_le_zero h0
      rw [this, zero_mul] at h2; omega
    exact Nat.eq_of_mul_eq_mul_left hc_pos (h1.trans h2.symm)
  · intro hgcd
    have hset := (unitaryRootSubgroup_card_dvd (K := K) (θ := θ) (by omega) hd₁ hd₁m).2
      d₂ hd₂ hd₂m hgcd
    exact ⟨mapQuotEquivOfSameUnitaryRoots (by omega) hd₁ hd₂ hH_hi hset⟩

-- Exact count over ℂ with complex conjugation: unitaryRootsCount ℂ conj m = m
lemma complex_unitaryRootsCount {m : ℕ} (hm : 0 < m) :
    unitaryRootsCount ℂ Complex.conjAe.toRingEquiv m = m := by
  unfold unitaryRootsCount
  let f : Fin m → {u : ℂ // u ^ m = 1 ∧ u * Complex.conjAe.toRingEquiv u = 1} := fun j =>
    ⟨Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / (m : ℂ)), by
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      constructor
      · rw [← Complex.exp_nat_mul]
        have harg : (m : ℂ) * (2 * Real.pi * Complex.I * (j.val : ℂ) / (m : ℂ)) =
            (j.val : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hm_ne]
        rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
      · change Complex.exp _ * (starRingEnd ℂ) (Complex.exp _) = 1
        rw [← Complex.exp_conj, ← Complex.exp_add]
        have hconj : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (j.val : ℂ) / (m : ℂ)) =
            -(2 * Real.pi * Complex.I * (j.val : ℂ) / (m : ℂ)) := by
          simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          ring
        rw [hconj, add_neg_cancel, Complex.exp_zero]⟩
  have hfbij : Function.Bijective f := by
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    constructor
    · intro a b hab
      have hv : Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (m : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (b.val : ℂ) / (m : ℂ)) :=
        congrArg Subtype.val hab
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hv
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h1 : ((a.val : ℂ) - (b.val : ℂ)) / (m : ℂ) = (n : ℂ) := by
        have h2 : (2 * Real.pi * Complex.I : ℂ) * (((a.val : ℂ) - (b.val : ℂ)) / (m : ℂ)) =
            (2 * Real.pi * Complex.I : ℂ) * (n : ℂ) := by
          have : 2 * Real.pi * Complex.I * (a.val : ℂ) / (m : ℂ) -
              2 * Real.pi * Complex.I * (b.val : ℂ) / (m : ℂ) =
              (n : ℂ) * (2 * Real.pi * Complex.I) := sub_eq_of_eq_add' hn
          calc (2 * Real.pi * Complex.I : ℂ) * (((a.val : ℂ) - (b.val : ℂ)) / (m : ℂ))
              = 2 * Real.pi * Complex.I * (a.val : ℂ) / (m : ℂ) -
                  2 * Real.pi * Complex.I * (b.val : ℂ) / (m : ℂ) := by ring
            _ = (n : ℂ) * (2 * Real.pi * Complex.I) := this
            _ = (2 * Real.pi * Complex.I : ℂ) * (n : ℂ) := mul_comm _ _
        exact mul_left_cancel₀ h2piI h2
      have h3 : (a.val : ℂ) - (b.val : ℂ) = (n : ℂ) * (m : ℂ) := (div_eq_iff hm_ne).mp h1
      have h4 : (a.val : ℤ) - (b.val : ℤ) = n * (m : ℤ) := by exact_mod_cast h3
      have ha_lt := a.isLt
      have hb_lt := b.isLt
      have hn0 : n = 0 := by nlinarith
      rw [hn0, zero_mul] at h4
      exact Fin.ext (by omega)
    · rintro ⟨u, hum, _⟩
      have hnorm_pow : ‖u‖ ^ m = 1 := by rw [← norm_pow, hum, norm_one]
      have hnorm : ‖u‖ = 1 := by
        have hnn : 0 ≤ ‖u‖ := norm_nonneg u
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ‖u‖ ^ m < 1 ^ m := pow_lt_pow_left₀ hlt hnn (Nat.ne_of_gt hm)
          rw [one_pow, hnorm_pow] at this; exact lt_irrefl 1 this
        · have : 1 ^ m < ‖u‖ ^ m := pow_lt_pow_left₀ hgt zero_le_one (Nat.ne_of_gt hm)
          rw [one_pow, hnorm_pow] at this; exact lt_irrefl 1 this
      have hu_exp : Complex.exp ((u.arg : ℂ) * Complex.I) = u := by
        have := Complex.norm_mul_exp_arg_mul_I u
        rw [hnorm, Complex.ofReal_one, one_mul] at this
        exact this
      have hexp1 : Complex.exp ((m : ℂ) * ((u.arg : ℂ) * Complex.I)) = 1 := by
        rw [Complex.exp_nat_mul, hu_exp, hum]
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
      have hrem_nn : 0 ≤ n % (m : ℤ) := Int.emod_nonneg n (by omega)
      have hrem_lt : n % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos n (by omega)
      let j : Fin m := ⟨(n % (m : ℤ)).toNat, by omega⟩
      refine ⟨j, Subtype.ext ?_⟩
      change Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / (m : ℂ)) = u
      rw [← hu_exp]
      have hj_int : (j.val : ℤ) = n % (m : ℤ) := Int.toNat_of_nonneg hrem_nn
      have hdiv_mod : (n : ℤ) = (m : ℤ) * (n / (m : ℤ)) + (j.val : ℤ) := by
        rw [hj_int]; exact (Int.mul_ediv_add_emod n (m : ℤ)).symm
      have hdiv_mod_c : (n : ℂ) = (m : ℂ) * ((n / (m : ℤ) : ℤ) : ℂ) + (j.val : ℂ) := by
        exact_mod_cast hdiv_mod
      have harg : (u.arg : ℂ) * Complex.I =
          2 * Real.pi * Complex.I * (j.val : ℂ) / (m : ℂ) +
            ((n / (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have h1 : (m : ℂ) * ((u.arg : ℂ) * Complex.I) =
            (m : ℂ) * (2 * Real.pi * Complex.I * (j.val : ℂ) / (m : ℂ) +
              ((n / (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
          rw [hn, hdiv_mod_c]; field_simp [hm_ne]; ring
        exact mul_left_cancel₀ hm_ne h1
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  calc Nat.card {u : ℂ // u ^ m = 1 ∧ u * Complex.conjAe.toRingEquiv u = 1}
      = Nat.card (Fin m) := (Nat.card_congr (Equiv.ofBijective f hfbij)).symm
    _ = m := Nat.card_fin m

-- -----------------------------------------------------------------------------
-- Final assembly matching OMA.S_mo_513441.main verbatim
-- -----------------------------------------------------------------------------

theorem solution :
    -- (1) Simply connected & adjoint cases over ℂ with θ = id:
    (∀ ℓ : ℕ, 2 ≤ ℓ →
      ElemTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) 1 =
        ImTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) 1 ∧
      ImTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) 1 =
        FullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) 1 ∧
      Nonempty (ElemTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) 1 ≃* Sp_sc ℂ ℓ) ∧
      ElemTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) (2 * ℓ) =
        ImTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) (2 * ℓ) ∧
      ImTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) (2 * ℓ) =
        FullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) (2 * ℓ) ∧
      Nonempty (ElemTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) (2 * ℓ) ≃* Sp_ad ℂ ℓ) ∧
      ¬ Nonempty (Sp_sc ℂ ℓ ≃* Sp_ad ℂ ℓ)) ∧
    -- (2) Complete intermediate-lattice collapse over ℂ with θ = id:
    (∀ ℓ d : ℕ, 2 ≤ ℓ → 0 < d → d ∣ 2 * ℓ →
      ElemTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d =
        ImTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d ∧
      (Odd d → Nonempty (ElemTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d ≃* Sp_sc ℂ ℓ)) ∧
      (Even d → Nonempty (ElemTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d ≃* Sp_ad ℂ ℓ)) ∧
      (Odd d → Nonempty (FullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d ≃* Sp_sc ℂ ℓ)) ∧
      (Even d → Odd (2 * ℓ / d) →
        Nonempty (FullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d ≃* Sp_ad ℂ ℓ)) ∧
      (Even d → Even (2 * ℓ / d) →
        Nonempty (FullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d ≃*
          (Sp_ad ℂ ℓ × Multiplicative (ZMod 2))) ∧
        ¬ Nonempty (FullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d ≃* Sp_sc ℂ ℓ) ∧
        ¬ Nonempty (FullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d ≃* Sp_ad ℂ ℓ))) ∧
    -- (3) Arbitrary fields k and commutative rings R with θ = id:
    ((∀ (k : Type) [Field k] (ℓ d : ℕ), 2 ≤ ℓ → 0 < d → d ∣ 2 * ℓ →
      ElemTwistedQuot k (2 * ℓ) (RingEquiv.refl k) d =
        ImTwistedQuot k (2 * ℓ) (RingEquiv.refl k) d ∧
      ((Odd d ∨ ringChar k = 2) →
        Nonempty (ElemTwistedQuot k (2 * ℓ) (RingEquiv.refl k) d ≃* Sp_sc k ℓ)) ∧
      ((Even d ∧ ringChar k ≠ 2) →
        Nonempty (ElemTwistedQuot k (2 * ℓ) (RingEquiv.refl k) d ≃* Sp_ad k ℓ)) ∧
      (ringChar k = 2 → Nonempty (Sp_sc k ℓ ≃* Sp_ad k ℓ)) ∧
      (ringChar k ≠ 2 → ¬ Nonempty (Sp_sc k ℓ ≃* Sp_ad k ℓ))) ∧
    (ImTwistedQuot ℝ 4 (RingEquiv.refl ℝ) 4 < FullFixedQuot ℝ 4 (RingEquiv.refl ℝ) 4 ∧
      ¬ Nonempty (FullFixedQuot ℝ 4 (RingEquiv.refl ℝ) 4 ≃* Sp_ad ℝ 2) ∧
      ¬ Nonempty (FullFixedQuot ℝ 4 (RingEquiv.refl ℝ) 4 ≃* Sp_sc ℝ 2)) ∧
    (∀ (R : Type) [CommRing R] (ℓ d : ℕ), 2 ≤ ℓ → 0 < d → d ∣ 2 * ℓ →
      Nonempty (FullFixedSL R (2 * ℓ) (RingEquiv.refl R) ≃* Sp_sc R ℓ) ∧
      (Odd d → Nonempty (ImTwistedQuot R (2 * ℓ) (RingEquiv.refl R) d ≃* Sp_sc R ℓ)) ∧
      (Even d → Nonempty (ImTwistedQuot R (2 * ℓ) (RingEquiv.refl R) d ≃* Sp_ad R ℓ)))) ∧
    -- (4) Isomorphisms between twisted groups of type A_ℓ with order-2 automorphism θ:
    ((∀ (K : Type) [Field K] (θ : K ≃+* K),
      (∀ x, θ (θ x) = x) → θ ≠ RingEquiv.refl K →
      ∀ ℓ d₁ d₂ : ℕ, 2 ≤ ℓ → 0 < d₁ → 0 < d₂ → d₁ ∣ ℓ + 1 → d₂ ∣ ℓ + 1 →
        (Nonempty (ImTwistedQuot K (ℓ + 1) θ d₁ ≃* ImTwistedQuot K (ℓ + 1) θ d₂) ↔
          Nat.gcd d₁ (unitaryRootsCount K θ (ℓ + 1)) =
            Nat.gcd d₂ (unitaryRootsCount K θ (ℓ + 1))) ∧
        (Nonempty (ElemTwistedQuot K (ℓ + 1) θ d₁ ≃* ElemTwistedQuot K (ℓ + 1) θ d₂) ↔
          Nat.gcd d₁ (unitaryRootsCount K θ (ℓ + 1)) =
            Nat.gcd d₂ (unitaryRootsCount K θ (ℓ + 1)))) ∧
    (∀ (R : Type) [CommRing R] (θ : R ≃+* R),
      (∀ x, θ (θ x) = x) →
      ∀ ℓ d₁ d₂ : ℕ, 2 ≤ ℓ → 0 < d₁ → 0 < d₂ → d₁ ∣ ℓ + 1 → d₂ ∣ ℓ + 1 →
        {u : R | u ^ d₁ = 1 ∧ u * θ u = 1} = {u : R | u ^ d₂ = 1 ∧ u * θ u = 1} →
        Nonempty (ImTwistedQuot R (ℓ + 1) θ d₁ ≃* ImTwistedQuot R (ℓ + 1) θ d₂) ∧
        Nonempty (ElemTwistedQuot R (ℓ + 1) θ d₁ ≃* ElemTwistedQuot R (ℓ + 1) θ d₂)) ∧
    (∀ ℓ d₁ d₂ : ℕ, 2 ≤ ℓ → 0 < d₁ → 0 < d₂ → d₁ ∣ ℓ + 1 → d₂ ∣ ℓ + 1 →
      (Nonempty (ImTwistedQuot ℂ (ℓ + 1) Complex.conjAe.toRingEquiv d₁ ≃*
          ImTwistedQuot ℂ (ℓ + 1) Complex.conjAe.toRingEquiv d₂) ↔ d₁ = d₂))) := by
  have hcharC : ringChar ℂ ≠ 2 := by rw [ringChar.eq_zero]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro ℓ hℓ
    have h1 := elemTwistedQuot_eq_imTwistedQuot_field ℂ ℓ 1
    have h2 : ImTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) 1 =
        FullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) 1 :=
      (complex_fullFixedQuot_eq_imTwistedQuot_odd (by omega) one_pos (one_dvd _) odd_one).symm
    have h3 : Nonempty (ElemTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) 1 ≃* Sp_sc ℂ ℓ) :=
      ⟨(MulEquiv.subgroupCongr h1).trans (imTwistedQuotEquivSpSc ℂ (by omega) one_pos odd_one)⟩
    have h4 := elemTwistedQuot_eq_imTwistedQuot_field ℂ ℓ (2 * ℓ)
    have h5 : ImTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) (2 * ℓ) =
        FullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) (2 * ℓ) :=
      (complex_fullFixedQuot_eq_imTwistedQuot_even_odd (by omega) (by omega) dvd_rfl
        ⟨ℓ, by omega⟩ (by rw [Nat.div_self (by omega)]; exact odd_one)).symm
    have h6 : Nonempty (ElemTwistedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) (2 * ℓ) ≃* Sp_ad ℂ ℓ) :=
      ⟨(MulEquiv.subgroupCongr h4).trans
        (imTwistedQuotEquivSpAd ℂ (by omega) (by omega) ⟨ℓ, by omega⟩)⟩
    have h7 : ¬ Nonempty (Sp_sc ℂ ℓ ≃* Sp_ad ℂ ℓ) := not_spScEquivSpAd_of_char_ne_two hℓ hcharC
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · -- Part 2
    intro ℓ d hℓ hd hddiv
    have h1 := elemTwistedQuot_eq_imTwistedQuot_field ℂ ℓ d
    refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
    · intro hodd
      exact ⟨(MulEquiv.subgroupCongr h1).trans (imTwistedQuotEquivSpSc ℂ (by omega) hd hodd)⟩
    · intro heven
      exact ⟨(MulEquiv.subgroupCongr h1).trans (imTwistedQuotEquivSpAd ℂ (by omega) hd heven)⟩
    · intro hodd
      have hff := complex_fullFixedQuot_eq_imTwistedQuot_odd (by omega) hd hddiv hodd
      exact ⟨(MulEquiv.subgroupCongr hff).trans (imTwistedQuotEquivSpSc ℂ (by omega) hd hodd)⟩
    · intro heven hodd_q
      have hff := complex_fullFixedQuot_eq_imTwistedQuot_even_odd (by omega) hd hddiv heven hodd_q
      exact ⟨(MulEquiv.subgroupCongr hff).trans (imTwistedQuotEquivSpAd ℂ (by omega) hd heven)⟩
    · intro heven heven_q
      let eProd := complexFullFixedQuotEquivProd hℓ hd hddiv heven heven_q
      have hne_hom : ∃ ψ : FullFixedQuot ℂ (2 * ℓ) (RingEquiv.refl ℂ) d →* Multiplicative (ZMod 2),
          ∃ q, ψ q ≠ 1 := by
        refine ⟨(MonoidHom.snd (Sp_ad ℂ ℓ) (Multiplicative (ZMod 2))).comp eProd.toMonoidHom,
          eProd.symm (1, Multiplicative.ofAdd (1 : ZMod 2)), ?_⟩
        simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
          MulEquiv.apply_symm_apply, MonoidHom.coe_snd]
        intro h
        have : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h
        exact absurd this (by decide)
      refine ⟨⟨eProd⟩, ?_, ?_⟩
      · rintro ⟨e⟩
        obtain ⟨ψ, q, hq⟩ := hne_hom
        have htriv := hom_Sp_sc_commGroup_eq_one (by norm_num : (2 : ℂ) ≠ 0)
          (by norm_num : (3 : ℂ) ≠ 0) (ψ.comp e.symm.toMonoidHom) (e q)
        simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
          MulEquiv.symm_apply_apply] at htriv
        exact hq htriv
      · rintro ⟨e⟩
        obtain ⟨ψ, q, hq⟩ := hne_hom
        have htriv := hom_Sp_ad_commGroup_eq_one (by norm_num : (2 : ℂ) ≠ 0)
          (by norm_num : (3 : ℂ) ≠ 0) (ψ.comp e.symm.toMonoidHom) (e q)
        simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
          MulEquiv.symm_apply_apply] at htriv
        exact hq htriv
  · -- Part 3
    refine ⟨?_, real_part3_obstruction, ?_⟩
    · intro k _ ℓ d hℓ hd _
      have h1 := elemTwistedQuot_eq_imTwistedQuot_field k ℓ d
      refine ⟨h1, ?_, ?_, ?_, ?_⟩
      · rintro (hodd | hchar)
        · exact ⟨(MulEquiv.subgroupCongr h1).trans (imTwistedQuotEquivSpSc k (by omega) hd hodd)⟩
        · rcases Nat.even_or_odd d with heven | hodd
          · exact ⟨(MulEquiv.subgroupCongr h1).trans
              ((imTwistedQuotEquivSpAd k (by omega) hd heven).trans
                (spScEquivSpAdOfCharTwo hchar).symm)⟩
          · exact ⟨(MulEquiv.subgroupCongr h1).trans (imTwistedQuotEquivSpSc k (by omega) hd hodd)⟩
      · rintro ⟨heven, _⟩
        exact ⟨(MulEquiv.subgroupCongr h1).trans (imTwistedQuotEquivSpAd k (by omega) hd heven)⟩
      · intro hchar; exact ⟨spScEquivSpAdOfCharTwo hchar⟩
      · intro hchar; exact not_spScEquivSpAd_of_char_ne_two hℓ hchar
    · intro R _ ℓ d hℓ hd _
      refine ⟨⟨fullFixedSLEquivSp R ℓ⟩, ?_, ?_⟩
      · intro hodd; exact ⟨imTwistedQuotEquivSpSc R (by omega) hd hodd⟩
      · intro heven; exact ⟨imTwistedQuotEquivSpAd R (by omega) hd heven⟩
  · -- Part 4
    refine ⟨?_, ?_, ?_⟩
    · intro K _ θ hθ hθ_ne ℓ d₁ d₂ hℓ hd₁ hd₂ hd₁m hd₂m
      exact ⟨part4_field_iff_subgroup (by omega) hd₁ hd₂ hd₁m hd₂m hθ hθ_ne
          (elemTwistedSL_le_fullFixedSL hθ) le_rfl,
        part4_field_iff_subgroup (by omega) hd₁ hd₂ hd₁m hd₂m hθ hθ_ne
          le_rfl (elemTwistedSL_le_fullFixedSL hθ)⟩
    · intro R _ θ hθ ℓ d₁ d₂ hℓ hd₁ hd₂ _ _ hset
      exact ⟨⟨mapQuotEquivOfSameUnitaryRoots (by omega) hd₁ hd₂ le_rfl hset⟩,
        ⟨mapQuotEquivOfSameUnitaryRoots (by omega) hd₁ hd₂
          (elemTwistedSL_le_fullFixedSL hθ) hset⟩⟩
    · intro ℓ d₁ d₂ hℓ hd₁ hd₂ hd₁m hd₂m
      have hconj_inv : ∀ z : ℂ, Complex.conjAe.toRingEquiv (Complex.conjAe.toRingEquiv z) = z :=
        fun z => Complex.conj_conj z
      have hconj_ne : Complex.conjAe.toRingEquiv ≠ RingEquiv.refl ℂ := by
        intro h
        have hI := congrArg (fun f : ℂ ≃+* ℂ => f Complex.I) h
        change (starRingEnd ℂ) Complex.I = Complex.I at hI
        rw [Complex.conj_I] at hI
        have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination -hI
        rcases mul_eq_zero.mp h2I with h2 | hI0
        · norm_num at h2
        · exact Complex.I_ne_zero hI0
      have hiff := (part4_field_iff_subgroup (by omega) hd₁ hd₂ hd₁m hd₂m hconj_inv hconj_ne
        (elemTwistedSL_le_fullFixedSL hconj_inv) le_rfl)
      rw [complex_unitaryRootsCount (by omega), Nat.gcd_eq_left hd₁m, Nat.gcd_eq_left hd₂m] at hiff
      exact hiff

end OMA.P_mo_513441

theorem OMA.solution : type_of% @OMA.S_mo_513441.main :=
  OMA.P_mo_513441.solution

import OMAStatements.S_mo_159365

/-!
# mo-159365: largest size for a randomness extractor

We prove both halves of `OMA.S_mo_159365.main`:
1. Achievability via the Leftover Hash Lemma using 2-universal linear hash functions
   over `ZMod 2` (and the trivial constant extractor when `ℓ ≤ 2 * loss ε`).
2. Counting upper bound `M ≤ 2 ^ ℓ / (1 - ε)` via the support of the joint law.
-/

open OMA.S_mo_159365

namespace OMA.P_mo_159365

private lemma sum_joint {α : Type*} {D M : ℕ} (hD : 0 < D) (f : α → Fin D → Fin M)
    (S : Finset α) (hS : S.Nonempty) :
    ∑ p : Fin M × Fin D, joint f S p = 1 := by
  unfold joint
  rw [← Finset.sum_div, Fintype.sum_prod_type]
  have hswap :
      ∑ m : Fin M, ∑ r : Fin D, ∑ x ∈ S, (if f x r = m then (1 : ℚ) else 0) =
      ∑ x ∈ S, ∑ r : Fin D, ∑ m : Fin M, (if f x r = m then (1 : ℚ) else 0) := by
    calc
      ∑ m : Fin M, ∑ r : Fin D, ∑ x ∈ S, (if f x r = m then (1 : ℚ) else 0)
        = ∑ m : Fin M, ∑ x ∈ S, ∑ r : Fin D, (if f x r = m then (1 : ℚ) else 0) := by
          congr 1 with m; exact Finset.sum_comm
      _ = ∑ x ∈ S, ∑ m : Fin M, ∑ r : Fin D, (if f x r = m then (1 : ℚ) else 0) :=
          Finset.sum_comm
      _ = ∑ x ∈ S, ∑ r : Fin D, ∑ m : Fin M, (if f x r = m then (1 : ℚ) else 0) := by
          congr 1 with x; exact Finset.sum_comm
  rw [hswap]
  have hS0 : (S.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  simp [hS0, hD0]

private lemma sum_target {D M : ℕ} (hM : 0 < M) (hD : 0 < D) :
    ∑ p : Fin M × Fin D, target (D := D) (M := M) p = 1 := by
  unfold target
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  field_simp [hM0, hD0]

private lemma sum_sub_le_tvd {γ : Type*} [Fintype γ] [DecidableEq γ] (p q : γ → ℚ)
    (hp : ∑ y, p y = 1) (hq : ∑ y, q y = 1) (A : Finset γ) :
    ∑ y ∈ A, (q y - p y) ≤ tvd p q := by
  unfold tvd
  have hsplit : ∑ y, |p y - q y| = ∑ y ∈ A, |p y - q y| + ∑ y ∈ Aᶜ, |p y - q y| :=
    (Finset.sum_add_sum_compl A (fun y => |p y - q y|)).symm
  have h1 : ∑ y ∈ A, (q y - p y) ≤ ∑ y ∈ A, |p y - q y| := by
    apply Finset.sum_le_sum
    intro y _
    rw [abs_sub_comm]
    exact le_abs_self (q y - p y)
  have h2 : ∑ y ∈ Aᶜ, (p y - q y) ≤ ∑ y ∈ Aᶜ, |p y - q y| := by
    apply Finset.sum_le_sum
    intro y _
    exact le_abs_self (p y - q y)
  have hcompl : ∑ y ∈ Aᶜ, (p y - q y) = ∑ y ∈ A, (q y - p y) := by
    have htot : ∑ y, (p y - q y) = 0 := by
      rw [Finset.sum_sub_distrib, hp, hq, sub_self]
    have hsp : ∑ y, (p y - q y) = ∑ y ∈ A, (p y - q y) + ∑ y ∈ Aᶜ, (p y - q y) :=
      (Finset.sum_add_sum_compl A (fun y => p y - q y)).symm
    have hneg : ∑ y ∈ A, (q y - p y) = - ∑ y ∈ A, (p y - q y) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    linarith
  linarith

private lemma upper_bound (ℓ : ℕ) (ε : ℚ) (hε1 : ε < 1) (M D : ℕ) (hM : 0 < M) (hD : 0 < D)
    (α : Type) (f : α → Fin D → Fin M) (S : Finset α) (hS : S.card = 2 ^ ℓ)
    (htvd : tvd (joint f S) target ≤ ε) :
    (M : ℚ) ≤ (2 ^ ℓ : ℚ) / (1 - ε) := by
  classical
  have hSpos : 0 < S.card := by rw [hS]; positivity
  have hSne : S.Nonempty := Finset.card_pos.mp hSpos
  let B : Finset (Fin M × Fin D) := Finset.univ.filter (fun p => ∃ x ∈ S, f x p.2 = p.1)
  let A : Finset (Fin M × Fin D) := Bᶜ
  have hBsub : B ⊆ Finset.univ.biUnion (fun r : Fin D => S.image (fun x => (f x r, r))) := by
    intro p hp
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨x, hxS, hfx⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨p.2, x, hxS, Prod.ext hfx rfl⟩
  have hBcard : B.card ≤ D * 2 ^ ℓ := by
    calc
      B.card ≤ (Finset.univ.biUnion (fun r : Fin D => S.image (fun x => (f x r, r)))).card :=
        Finset.card_le_card hBsub
      _ ≤ ∑ r : Fin D, (S.image (fun x => (f x r, r))).card := Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin D, S.card := Finset.sum_le_sum fun r _ => Finset.card_image_le
      _ = D * 2 ^ ℓ := by simp [hS]
  have hAzero : ∀ p ∈ A, joint f S p = 0 := by
    intro p hp
    have hpB : p ∉ B := Finset.mem_compl.mp hp
    have hne : ∀ x ∈ S, f x p.2 ≠ p.1 := by
      intro x hx hfx
      exact hpB (Finset.mem_filter.mpr ⟨Finset.mem_univ p, x, hx, hfx⟩)
    unfold joint
    rw [Finset.sum_eq_zero (fun x hx => if_neg (hne x hx)), zero_div]
  have hsumA : ∑ p ∈ A, (target (D := D) (M := M) p - joint f S p) =
      (A.card : ℚ) / ((M : ℚ) * (D : ℚ)) := by
    calc
      ∑ p ∈ A, (target (D := D) (M := M) p - joint f S p)
        = ∑ _p ∈ A, (1 / ((M : ℚ) * (D : ℚ))) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [hAzero p hp, sub_zero]; rfl
      _ = (A.card : ℚ) / ((M : ℚ) * (D : ℚ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hAcard_add : A.card + B.card = M * D := by
    have h := Finset.card_compl_add_card B
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    exact h
  have hAcard_q : (M : ℚ) * (D : ℚ) - (D : ℚ) * (2 ^ ℓ : ℚ) ≤ (A.card : ℚ) := by
    have h1 : (A.card : ℚ) + (B.card : ℚ) = (M : ℚ) * (D : ℚ) := by exact_mod_cast hAcard_add
    have h2 : (B.card : ℚ) ≤ (D : ℚ) * (2 ^ ℓ : ℚ) := by exact_mod_cast hBcard
    linarith
  have hMpos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
  have hMDpos : (0 : ℚ) < (M : ℚ) * (D : ℚ) := mul_pos hMpos hDpos
  have hlb : 1 - (2 ^ ℓ : ℚ) / (M : ℚ) ≤ (A.card : ℚ) / ((M : ℚ) * (D : ℚ)) := by
    rw [le_div_iff₀ hMDpos]
    have hcalc : (1 - (2 ^ ℓ : ℚ) / (M : ℚ)) * ((M : ℚ) * (D : ℚ)) =
        (M : ℚ) * (D : ℚ) - (D : ℚ) * (2 ^ ℓ : ℚ) := by
      field_simp [hMpos.ne']
    linarith
  have hle : 1 - (2 ^ ℓ : ℚ) / (M : ℚ) ≤ ε := by
    have htvd' := sum_sub_le_tvd (joint f S) (target (D := D) (M := M))
      (sum_joint hD f S hSne) (sum_target hM hD) A
    linarith
  have h1mε : 0 < 1 - ε := by linarith
  rw [le_div_iff₀ h1mε]
  have hstep : 1 - ε ≤ (2 ^ ℓ : ℚ) / (M : ℚ) := by linarith
  have hmul := (le_div_iff₀ hMpos).mp hstep
  linarith

private lemma two_pow_div_le_sq (ℓ : ℕ) (ε : ℚ) (hε0 : 0 < ε) (h : 2 * loss ε ≤ ℓ) :
    ((2 ^ (ℓ - 2 * loss ε) : ℚ) / (2 ^ ℓ : ℚ)) ≤ ε ^ 2 := by
  have hε0r : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε0
  have hceil : Real.logb 2 ((ε : ℝ)⁻¹) ≤ (loss ε : ℝ) := Nat.le_ceil _
  have hrpow : (2 : ℝ) ^ (Real.logb 2 ((ε : ℝ)⁻¹)) ≤ (2 : ℝ) ^ (loss ε : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hceil
  rw [Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hε0r), Real.rpow_natCast] at hrpow
  have h1r : (1 : ℝ) ≤ (ε : ℝ) * (2 : ℝ) ^ (loss ε) := by
    have := mul_le_mul_of_nonneg_left hrpow hε0r.le
    rwa [mul_inv_cancel₀ hε0r.ne'] at this
  have hsq : (1 : ℝ) ≤ ((ε : ℝ) * (2 : ℝ) ^ (loss ε)) ^ 2 := by nlinarith
  have hsq' : (1 : ℝ) ≤ (ε : ℝ) ^ 2 * (2 : ℝ) ^ (2 * loss ε) := by
    calc
      (1 : ℝ) ≤ ((ε : ℝ) * (2 : ℝ) ^ (loss ε)) ^ 2 := hsq
      _ = (ε : ℝ) ^ 2 * ((2 : ℝ) ^ (loss ε)) ^ 2 := by ring
      _ = (ε : ℝ) ^ 2 * (2 : ℝ) ^ (2 * loss ε) := by rw [← pow_mul, mul_comm (loss ε) 2]
  have hsq_q : (1 : ℚ) ≤ ε ^ 2 * (2 : ℚ) ^ (2 * loss ε) := by exact_mod_cast hsq'
  have hpow : (2 : ℚ) ^ ℓ = (2 : ℚ) ^ (ℓ - 2 * loss ε) * (2 : ℚ) ^ (2 * loss ε) := by
    rw [← pow_add, Nat.sub_add_cancel h]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (2 * loss ε) := by positivity
  rw [hpow, div_mul_eq_div_div, div_self (by positivity : (2 : ℚ) ^ (ℓ - 2 * loss ε) ≠ 0)]
  rw [div_le_iff₀ hpos]
  linarith

private lemma zmod2_eq_one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
  fin_cases z
  · exact absurd rfl hz
  · rfl

private lemma card_mulVec_eq_zero (m k : ℕ) (v : Fin k → ZMod 2) (hv : v ≠ 0) :
    Fintype.card {A : Matrix (Fin m) (Fin k) (ZMod 2) // A.mulVec v = 0} * 2 ^ m =
      Fintype.card (Matrix (Fin m) (Fin k) (ZMod 2)) := by
  have hex : ∃ j₀ : Fin k, v j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  rcases hex with ⟨j₀, hj₀⟩
  have hv1 : v j₀ = 1 := zmod2_eq_one_of_ne_zero hj₀
  let e : {A : Matrix (Fin m) (Fin k) (ZMod 2) // A.mulVec v = 0} × (Fin m → ZMod 2) ≃
      Matrix (Fin m) (Fin k) (ZMod 2) :=
    { toFun := fun ⟨⟨A, _⟩, u⟩ i j => if j = j₀ then A i j + u i else A i j
      invFun := fun B =>
        (⟨fun i j => if j = j₀ then B i j - B.mulVec v i else B i j, by
          ext i
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
          have hterm : ∀ j : Fin k,
              (if j = j₀ then B i j - (∑ j', B i j' * v j') else B i j) * v j =
              B i j * v j - if j = j₀ then (∑ j', B i j' * v j') * v j else 0 := by
            intro j
            split_ifs <;> ring
          simp_rw [hterm]
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
          simp [hv1]⟩,
         B.mulVec v)
      left_inv := by
        rintro ⟨⟨A, hA⟩, u⟩
        have hmul : (Matrix.of (fun i j => if j = j₀ then A i j + u i else A i j)).mulVec v = u := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
          have hterm : ∀ j : Fin k,
              (if j = j₀ then A i j + u i else A i j) * v j =
              A i j * v j + if j = j₀ then u i * v j else 0 := by
            intro j
            split_ifs <;> ring
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          have hAi : ∑ j : Fin k, A i j * v j = 0 := congr_fun hA i
          simp [hAi, hv1]
        apply Prod.ext
        · apply Subtype.ext
          ext i j
          dsimp only
          have hmuli : (Matrix.mulVec (fun i j => if j = j₀ then A i j + u i else A i j) v) i = u i :=
            congr_fun hmul i
          rw [hmuli]
          split_ifs <;> ring
        · exact hmul
      right_inv := by
        intro B
        ext i j
        simp only
        split_ifs <;> ring }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
  exact hcard

private lemma sum_joint_sq {α : Type*} [DecidableEq α] {D M : ℕ} (f : α → Fin D → Fin M)
    (S : Finset α) :
    ∑ p : Fin M × Fin D, (joint f S p) ^ 2 =
      (∑ x ∈ S, ∑ y ∈ S, ((Finset.univ.filter (fun r : Fin D => f x r = f y r)).card : ℚ)) /
        (((S.card : ℚ) * (D : ℚ)) ^ 2) := by
  unfold joint
  simp_rw [div_pow]
  rw [← Finset.sum_div, Fintype.sum_prod_type]
  congr 1
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  have hswap1 :
      ∑ m : Fin M, ∑ r : Fin D, ∑ x ∈ S, ∑ y ∈ S,
        (if f x r = m then (1 : ℚ) else 0) * (if f y r = m then (1 : ℚ) else 0) =
      ∑ x ∈ S, ∑ y ∈ S, ∑ r : Fin D, ∑ m : Fin M,
        (if f x r = m then (1 : ℚ) else 0) * (if f y r = m then (1 : ℚ) else 0) := by
    calc
      ∑ m : Fin M, ∑ r : Fin D, ∑ x ∈ S, ∑ y ∈ S,
          (if f x r = m then (1 : ℚ) else 0) * (if f y r = m then (1 : ℚ) else 0)
        = ∑ r : Fin D, ∑ m : Fin M, ∑ x ∈ S, ∑ y ∈ S,
            (if f x r = m then (1 : ℚ) else 0) * (if f y r = m then (1 : ℚ) else 0) :=
          Finset.sum_comm
      _ = ∑ r : Fin D, ∑ x ∈ S, ∑ m : Fin M, ∑ y ∈ S,
            (if f x r = m then (1 : ℚ) else 0) * (if f y r = m then (1 : ℚ) else 0) := by
          congr 1 with r; exact Finset.sum_comm
      _ = ∑ r : Fin D, ∑ x ∈ S, ∑ y ∈ S, ∑ m : Fin M,
            (if f x r = m then (1 : ℚ) else 0) * (if f y r = m then (1 : ℚ) else 0) := by
          congr 1 with r; congr 1 with x; exact Finset.sum_comm
      _ = ∑ x ∈ S, ∑ r : Fin D, ∑ y ∈ S, ∑ m : Fin M,
            (if f x r = m then (1 : ℚ) else 0) * (if f y r = m then (1 : ℚ) else 0) :=
          Finset.sum_comm
      _ = ∑ x ∈ S, ∑ y ∈ S, ∑ r : Fin D, ∑ m : Fin M,
            (if f x r = m then (1 : ℚ) else 0) * (if f y r = m then (1 : ℚ) else 0) := by
          congr 1 with x; exact Finset.sum_comm
  rw [hswap1]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hinner : ∀ r : Fin D,
      ∑ m : Fin M, (if f x r = m then (1 : ℚ) else 0) * (if f y r = m then (1 : ℚ) else 0) =
      if f x r = f y r then (1 : ℚ) else 0 := by
    intro r
    have h1 : ∀ m : Fin M,
        (if f x r = m then (1 : ℚ) else 0) * (if f y r = m then (1 : ℚ) else 0) =
        if m = f x r then (if f y r = m then (1 : ℚ) else 0) else 0 := by
      intro m
      by_cases h : f x r = m
      · subst h; simp
      · have h' : m ≠ f x r := Ne.symm h
        simp [h, h']
    simp_rw [h1]
    rw [Finset.sum_ite_eq']
    by_cases h : f x r = f y r
    · simp [h]
    · have h' : f y r ≠ f x r := Ne.symm h
      simp [h, h']
  simp_rw [hinner]
  rw [Finset.sum_boole]

private lemma achievability (ℓ : ℕ) (ε : ℚ) (hε0 : 0 < ε) (α : Type) [Fintype α] :
    ∃ (D : ℕ), 0 < D ∧ ∃ (f : α → Fin D → Fin (achievableM ℓ ε)),
      ∀ S : Finset α, S.card = 2 ^ ℓ →
        tvd (joint f S) target ≤ ε := by
  classical
  set m : ℕ := ℓ - 2 * loss ε
  set M : ℕ := achievableM ℓ ε
  have hMdef : M = 2 ^ m := rfl
  have hMpos : 0 < M := by rw [hMdef]; positivity
  by_cases hm : m = 0
  · refine ⟨1, by omega, fun _ _ => ⟨0, by rw [hMdef, hm]; omega⟩, ?_⟩
    intro S hS
    have hM1 : M = 1 := by rw [hMdef, hm]; norm_num
    have hS0 : (S.card : ℚ) ≠ 0 := by rw [hS]; positivity
    have hEq : ∀ p : Fin M × Fin 1, joint (fun _ _ => ⟨0, by omega⟩) S p = target p := by
      intro p
      have hp1 : (⟨0, by omega⟩ : Fin M) = p.1 := Fin.ext (by omega)
      unfold joint target
      simp [hp1, hS0, hM1]
    unfold tvd
    simp [hEq, hε0.le]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have h2l : 2 * loss ε ≤ ℓ := by omega
    let k : ℕ := Fintype.card α
    have hcard_le : Fintype.card α ≤ Fintype.card (Fin k → ZMod 2) := by
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      exact Nat.lt_two_pow_self.le
    obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard_le
    let Seed := Matrix (Fin m) (Fin k) (ZMod 2)
    let D : ℕ := Fintype.card Seed
    have hDpos : 0 < D := Fintype.card_pos
    let eD : Fin D ≃ Seed := (Fintype.equivFin Seed).symm
    let eM : (Fin m → ZMod 2) ≃ Fin M :=
      Fintype.equivFinOfCardEq (by simp [hMdef])
    let f : α → Fin D → Fin M := fun x r => eM ((eD r).mulVec (ι x))
    refine ⟨D, hDpos, f, ?_⟩
    intro S hS
    have hSpos : 0 < S.card := by rw [hS]; positivity
    have hSne : S.Nonempty := Finset.card_pos.mp hSpos
    have hcoll : ∀ x y : α, x ≠ y →
        ((Finset.univ.filter (fun r : Fin D => f x r = f y r)).card : ℚ) =
          (D : ℚ) / (M : ℚ) := by
      intro x y hxy
      have hv : ι x - ι y ≠ 0 := by
        intro h
        exact hxy (ι.injective (sub_eq_zero.mp h))
      have hiff : ∀ r : Fin D, f x r = f y r ↔ (eD r).mulVec (ι x - ι y) = 0 := by
        intro r
        simp only [f, EmbeddingLike.apply_eq_iff_eq, Matrix.mulVec_sub, sub_eq_zero]
      have hcard_eq : (Finset.univ.filter (fun r : Fin D => f x r = f y r)).card =
          Fintype.card {A : Seed // A.mulVec (ι x - ι y) = 0} := by
        rw [← Fintype.card_subtype]
        refine Fintype.card_congr
          { toFun := fun ⟨r, hr⟩ => ⟨eD r, (hiff r).mp hr⟩
            invFun := fun ⟨A, hA⟩ => ⟨eD.symm A, (hiff (eD.symm A)).mpr (by simpa using hA)⟩
            left_inv := fun ⟨r, _⟩ => by ext; simp
            right_inv := fun ⟨A, _⟩ => by ext; simp }
      have hnat : (Finset.univ.filter (fun r : Fin D => f x r = f y r)).card * M = D := by
        rw [hcard_eq, hMdef]
        exact card_mulVec_eq_zero m k (ι x - ι y) hv
      have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
      have hq : ((Finset.univ.filter (fun r : Fin D => f x r = f y r)).card : ℚ) * (M : ℚ) =
          (D : ℚ) := by exact_mod_cast hnat
      exact eq_div_of_mul_eq hM0 hq
    have hsum_coll :
        ∑ x ∈ S, ∑ y ∈ S, ((Finset.univ.filter (fun r : Fin D => f x r = f y r)).card : ℚ) ≤
          (S.card : ℚ) * (D : ℚ) + (S.card : ℚ) ^ 2 * ((D : ℚ) / (M : ℚ)) := by
      have hrow : ∀ x ∈ S,
          ∑ y ∈ S, ((Finset.univ.filter (fun r : Fin D => f x r = f y r)).card : ℚ) ≤
            (D : ℚ) + (S.card : ℚ) * ((D : ℚ) / (M : ℚ)) := by
        intro x hx
        rw [← Finset.add_sum_erase S _ hx]
        have hdiag : ((Finset.univ.filter (fun r : Fin D => f x r = f x r)).card : ℚ) = (D : ℚ) := by
          simp
        rw [hdiag]
        have hoff : ∑ y ∈ S.erase x,
            ((Finset.univ.filter (fun r : Fin D => f x r = f y r)).card : ℚ) =
            ((S.erase x).card : ℚ) * ((D : ℚ) / (M : ℚ)) := by
          calc
            ∑ y ∈ S.erase x, ((Finset.univ.filter (fun r : Fin D => f x r = f y r)).card : ℚ)
              = ∑ _y ∈ S.erase x, ((D : ℚ) / (M : ℚ)) := by
                refine Finset.sum_congr rfl fun y hy => ?_
                exact hcoll x y (Finset.ne_of_mem_erase hy).symm
            _ = ((S.erase x).card : ℚ) * ((D : ℚ) / (M : ℚ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        rw [hoff]
        have herase : ((S.erase x).card : ℚ) ≤ (S.card : ℚ) := by
          exact_mod_cast Finset.card_erase_le
        have hDMnonneg : (0 : ℚ) ≤ (D : ℚ) / (M : ℚ) := by positivity
        nlinarith
      calc
        ∑ x ∈ S, ∑ y ∈ S, ((Finset.univ.filter (fun r : Fin D => f x r = f y r)).card : ℚ)
          ≤ ∑ _x ∈ S, ((D : ℚ) + (S.card : ℚ) * ((D : ℚ) / (M : ℚ))) :=
            Finset.sum_le_sum hrow
        _ = (S.card : ℚ) * (D : ℚ) + (S.card : ℚ) ^ 2 * ((D : ℚ) / (M : ℚ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hMqpos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hMpos
    have hDqpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hDpos
    have hSqpos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr hSpos
    have hL2_joint : ∑ p : Fin M × Fin D, (joint f S p) ^ 2 ≤
        1 / ((S.card : ℚ) * (D : ℚ)) + 1 / ((M : ℚ) * (D : ℚ)) := by
      rw [sum_joint_sq]
      rw [div_le_iff₀ (by positivity : (0 : ℚ) < ((S.card : ℚ) * (D : ℚ)) ^ 2)]
      have hcalc : (1 / ((S.card : ℚ) * (D : ℚ)) + 1 / ((M : ℚ) * (D : ℚ))) *
          ((S.card : ℚ) * (D : ℚ)) ^ 2 =
          (S.card : ℚ) * (D : ℚ) + (S.card : ℚ) ^ 2 * ((D : ℚ) / (M : ℚ)) := by
        field_simp [hSqpos.ne', hDqpos.ne', hMqpos.ne']
      linarith
    have hL2_diff : ∑ p : Fin M × Fin D, (joint f S p - target p) ^ 2 =
        (∑ p : Fin M × Fin D, (joint f S p) ^ 2) - 1 / ((M : ℚ) * (D : ℚ)) := by
      have hexp : ∀ p : Fin M × Fin D, (joint f S p - target p) ^ 2 =
          (joint f S p) ^ 2 - 2 * (1 / ((M : ℚ) * (D : ℚ))) * joint f S p +
            (1 / ((M : ℚ) * (D : ℚ))) ^ 2 := by
        intro p; unfold target; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [sum_joint hDpos f S hSne]
      have hconst : ∑ _p : Fin M × Fin D, (1 / ((M : ℚ) * (D : ℚ))) ^ 2 =
          1 / ((M : ℚ) * (D : ℚ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
        field_simp [hMqpos.ne', hDqpos.ne']
      rw [hconst]
      ring
    have hL2_le : ∑ p : Fin M × Fin D, (joint f S p - target p) ^ 2 ≤
        1 / ((2 ^ ℓ : ℚ) * (D : ℚ)) := by
      rw [hL2_diff]
      have hSq : (S.card : ℚ) = (2 ^ ℓ : ℚ) := by exact_mod_cast hS
      rw [hSq] at hL2_joint
      linarith
    have hCS : (∑ p : Fin M × Fin D, |joint f S p - target p|) ^ 2 ≤
        (Fintype.card (Fin M × Fin D) : ℚ) *
          ∑ p : Fin M × Fin D, |joint f S p - target p| ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin M × Fin D)))
        (f := fun p => |joint f S p - target p|)
    simp_rw [sq_abs] at hCS
    have hcardMD : (Fintype.card (Fin M × Fin D) : ℚ) = (M : ℚ) * (D : ℚ) := by
      simp [Fintype.card_prod]
    rw [hcardMD] at hCS
    have hL1_sq : (∑ p : Fin M × Fin D, |joint f S p - target p|) ^ 2 ≤ ε ^ 2 := by
      calc
        (∑ p : Fin M × Fin D, |joint f S p - target p|) ^ 2
          ≤ ((M : ℚ) * (D : ℚ)) * (1 / ((2 ^ ℓ : ℚ) * (D : ℚ))) := by
            have hmul := mul_le_mul_of_nonneg_left hL2_le (by positivity : (0 : ℚ) ≤ (M : ℚ) * (D : ℚ))
            exact hCS.trans hmul
        _ = (2 ^ m : ℚ) / (2 ^ ℓ : ℚ) := by
            have hMq : (M : ℚ) = (2 ^ m : ℚ) := by exact_mod_cast hMdef
            rw [hMq]
            field_simp [hDqpos.ne']
        _ ≤ ε ^ 2 := two_pow_div_le_sq ℓ ε hε0 h2l
    have hL1_nonneg : 0 ≤ ∑ p : Fin M × Fin D, |joint f S p - target p| :=
      Finset.sum_nonneg fun p _ => abs_nonneg _
    have hL1_le : ∑ p : Fin M × Fin D, |joint f S p - target p| ≤ ε := by
      nlinarith
    unfold tvd
    linarith

end OMA.P_mo_159365

theorem OMA.solution : type_of% @OMA.S_mo_159365.main := by
  intro ℓ ε hε0 hε1
  exact ⟨fun α _ => OMA.P_mo_159365.achievability ℓ ε hε0 α,
    fun M D hM hD α f S hS htvd => OMA.P_mo_159365.upper_bound ℓ ε hε1 M D hM hD α f S hS htvd⟩

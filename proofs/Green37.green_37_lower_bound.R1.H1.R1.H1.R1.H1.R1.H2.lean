import OMAReductions.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand

-- Step H2 of reduction Green37.green_37_lower_bound.R1.H1.R1.H1.R1.H1.R1
-- Credit: @estebanlearns
-- Unwrap-and-fold from the finite plane ZMod p × ZMod p into the line ZMod P:
-- a K-AP Kakeya set S ⊆ ZMod p × ZMod p is lifted digit-wise to ℕ (at most K^2 lifts per point),
-- folded by (x, y) ↦ x + p y, and reduced modulo a Bertrand prime p^2 < P ≤ 2 p^2.
-- The p^2 - 1 nonzero directions become distinct common differences in ZMod P.

/-!
# Step H2 of Reduction Green37.green_37_lower_bound.R1.H1.R1.H1.R1.H1.R1
-/

lemma q1 {q : ℕ} {a b : ℕ}
    (ha : a < q) (hb : b < q) (h : (a : ZMod q) = (b : ZMod q)) : a = b := by
  have z2 : ∀ u v : ℕ, v ≤ u → u < q → (u : ZMod q) = (v : ZMod q) → u = v := by
    intro u v z16 z15 z13
    have z3 : v + (u - v) = u := by omega
    have z0 : ((v + (u - v) : ℕ) : ZMod q) = (u : ZMod q) := congr_arg Nat.cast z3
    rw [Nat.cast_add, z13] at z0
    have z10 : ((u - v : ℕ) : ZMod q) = 0 :=
      add_left_cancel (z0.trans (add_zero (v : ZMod q)).symm)
    obtain ⟨k, hk⟩ := (CharP.cast_eq_zero_iff (ZMod q) q (u - v)).mp z10
    by_cases hk0 : k = 0
    · subst hk0
      omega
    · have z14 : q * 1 ≤ q * k := Nat.mul_le_mul_left q (by omega)
      omega
  rcases le_total b a with z9 | z7
  · exact z2 a b z9 ha h
  · exact (z2 b a z7 hb h.symm).symm

lemma base_encode_inj {M : ℕ} {p₁ p₂ : ℕ × ℕ}
    (hp₁ : p₁.1 < M) (hp₂ : p₂.1 < M)
    (heq : p₁.1 + M * p₁.2 = p₂.1 + M * p₂.2) : p₁ = p₂ := by
  have z1 : 0 < M := by omega
  have z11 : (p₁.1 + M * p₁.2) % M = p₁.1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp₁]
  have z12 : (p₂.1 + M * p₂.2) % M = p₂.1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp₂]
  have z4 : p₁.1 = p₂.1 := by rw [← z11, ← z12, heq]
  have z5 : M * p₁.2 = M * p₂.2 := by omega
  have z6 : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left z1 z5
  exact Prod.ext z4 z6

lemma q2 {p a b : ℕ} (ha : a < p) (hb : b < p) : a + p * b < p ^ 2 := by
  have z8 : b + 1 ≤ p := hb
  have hm : p * (b + 1) ≤ p * p := Nat.mul_le_mul_left p z8
  rw [Nat.mul_add, Nat.mul_one] at hm
  rw [pow_two]
  omega

lemma q3 {p K a j d : ℕ} (hp : 0 < p) (ha : a < p) (hd : d < p) (hj : j < K) :
    (a + j * d) / p < K := by
  rw [Nat.div_lt_iff_lt_mul hp]
  have h1 : j * d ≤ j * p := Nat.mul_le_mul_left j (le_of_lt hd)
  have h2 : (j + 1) * p ≤ K * p := Nat.mul_le_mul_right p hj
  have h3 : (j + 1) * p = j * p + p := by ring
  omega

lemma q4 {p : ℕ} [NeZero p] (x d : ZMod p) (j : ℕ) :
    (x + j • d).val = (x.val + j * d.val) % p := by
  have z0 : ((x.val + j * d.val : ℕ) : ZMod p) = x + j • d := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, nsmul_eq_mul]
  rw [← z0, ZMod.val_natCast]

theorem OMA.solution : OMA.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro K p hK hp S z11
  have : NeZero p := ⟨hp.ne_zero⟩
  have z1 : 0 < p := hp.pos
  have z10 : 2 ≤ p := hp.two_le
  have z8 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  obtain ⟨P, hP_prime, hP_gt, hP_le⟩ := Nat.exists_prime_lt_and_le_two_mul (p ^ 2) z8
  refine ⟨P, hP_prime, le_of_lt hP_gt, hP_le, ?_⟩
  let enc : ZMod p × ZMod p → ℕ := fun x => x.1.val + p * x.2.val
  let z4 : (ZMod p × ZMod p) × (ℕ × ℕ) → ZMod P := fun z =>
    ((z.1.1.val + p * z.2.1 + p * (z.1.2.val + p * z.2.2) : ℕ) : ZMod P)
  let A : Finset (ZMod P) := (S ×ˢ (Finset.range K ×ˢ Finset.range K)).image z4
  let D : Finset (ZMod P) :=
    ((Finset.univ : Finset (ZMod p × ZMod p)).erase 0).image (fun x => ((enc x : ℕ) : ZMod P))
  have z6 : A.card ≤ K ^ 2 * S.card := by
    have h1 : A.card ≤ (S ×ˢ (Finset.range K ×ˢ Finset.range K)).card := Finset.card_image_le
    have h2 : (S ×ˢ (Finset.range K ×ˢ Finset.range K)).card = K ^ 2 * S.card := by
      rw [Finset.card_product, Finset.card_product, Finset.card_range]
      ring
    rw [h2] at h1
    exact h1
  have z0 : ∀ x : ZMod p × ZMod p, enc x < P := by
    intro x
    have h1 : enc x < p ^ 2 := q2 (ZMod.val_lt x.1) (ZMod.val_lt x.2)
    exact lt_trans h1 hP_gt
  have z3 : Set.InjOn (fun x : ZMod p × ZMod p => ((enc x : ℕ) : ZMod P))
      (((Finset.univ : Finset (ZMod p × ZMod p)).erase 0 : Finset (ZMod p × ZMod p)) :
        Set (ZMod p × ZMod p)) := by
    intro x _ y _ z21
    have z15 : enc x = enc y := q1 (z0 x) (z0 y) z21
    have z5 : ((x.1.val, x.2.val) : ℕ × ℕ) = (y.1.val, y.2.val) :=
      base_encode_inj (M := p) (ZMod.val_lt x.1) (ZMod.val_lt y.1) z15
    have h1 : x.1.val = y.1.val := congr_arg Prod.fst z5
    have h2 : x.2.val = y.2.val := congr_arg Prod.snd z5
    exact Prod.ext (ZMod.val_injective p h1) (ZMod.val_injective p h2)
  have z7 : D.card = p * p - 1 := by
    have h1 : D.card = ((Finset.univ : Finset (ZMod p × ZMod p)).erase 0).card :=
      Finset.card_image_of_injOn z3
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_prod, ZMod.card]
  have z2 : P ≤ 4 * D.card := by
    rw [z7]
    have z22 : 4 ≤ p * p := Nat.mul_le_mul z10 z10
    have z20 : p ^ 2 = p * p := pow_two p
    rw [z20] at hP_le
    omega
  refine ⟨A, D, z6, z2, ?_⟩
  intro δ hδ
  obtain ⟨d, hd_mem, rfl⟩ := Finset.mem_image.mp hδ
  have z14 : d ≠ 0 := Finset.ne_of_mem_erase hd_mem
  obtain ⟨a, ha⟩ := z11 d z14
  refine ⟨((enc a : ℕ) : ZMod P), fun j hj => ?_⟩
  have hs : a + j • d ∈ S := ha j hj
  set n₁ : ℕ := a.1.val + j * d.1.val with hn₁
  set n₂ : ℕ := a.2.val + j * d.2.val with hn₂
  have z18 : (a + j • d).1.val = n₁ % p := by
    rw [hn₁, ← q4]
    rfl
  have z19 : (a + j • d).2.val = n₂ % p := by
    rw [hn₂, ← q4]
    rfl
  have z16 : n₁ / p < K := q3 z1 (ZMod.val_lt a.1) (ZMod.val_lt d.1) hj
  have z17 : n₂ / p < K := q3 z1 (ZMod.val_lt a.2) (ZMod.val_lt d.2) hj
  have z12 : (a + j • d, (n₁ / p, n₂ / p)) ∈ S ×ˢ (Finset.range K ×ˢ Finset.range K) :=
    Finset.mem_product.mpr
      ⟨hs, Finset.mem_product.mpr ⟨Finset.mem_range.mpr z16, Finset.mem_range.mpr z17⟩⟩
  have z13 : (a + j • d).1.val + p * (n₁ / p) + p * ((a + j • d).2.val + p * (n₂ / p)) =
      enc a + j * enc d := by
    rw [z18, z19, Nat.mod_add_div n₁ p, Nat.mod_add_div n₂ p, hn₁, hn₂]
    simp only [enc]
    ring
  have z9 : z4 (a + j • d, (n₁ / p, n₂ / p)) =
      ((enc a : ℕ) : ZMod P) + j • ((enc d : ℕ) : ZMod P) := by
    simp only [z4]
    rw [z13, Nat.cast_add, Nat.cast_mul, nsmul_eq_mul]
  exact Finset.mem_image.mpr ⟨_, z12, z9⟩

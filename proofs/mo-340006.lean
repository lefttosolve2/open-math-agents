import OMAStatements.S_mo_340006
import Mathlib

namespace OMA.W275

theorem det_le (M a b c d e f : ℤ) (ha0 : 0 ≤ a) (haM : a ≤ M) (hb0 : 0 ≤ b) (hbM : b ≤ M)
    (hc0 : 0 ≤ c) (hcM : c ≤ M) (hd0 : 0 ≤ d) (hdM : d ≤ M) (he0 : 0 ≤ e) (heM : e ≤ M)
    (hf0 : 0 ≤ f) (hfM : f ≤ M) :
    (c - a) * (f - b) - (e - a) * (d - b) ≤ M ^ 2 := by
  have hM : 0 ≤ M := le_trans ha0 haM
  have key : ∀ t u : ℤ, 0 ≤ t → t ≤ M → ∃ s : ℤ, (s = 0 ∨ s = M) ∧ t * u ≤ s * u := by
    intro t u h0 h1
    rcases le_total 0 u with h | h
    · exact ⟨M, Or.inr rfl, by nlinarith⟩
    · exact ⟨0, Or.inl rfl, by nlinarith⟩
  obtain ⟨s1, hs1, h1⟩ := key a (d - f) ha0 haM
  obtain ⟨s2, hs2, h2⟩ := key c (f - b) hc0 hcM
  obtain ⟨s3, hs3, h3⟩ := key e (b - d) he0 heM
  have hexp : (c - a) * (f - b) - (e - a) * (d - b)
      = a * (d - f) + c * (f - b) + e * (b - d) := by ring
  rw [hexp]
  have q1 := mul_nonneg hM hb0
  have q2 := mul_le_mul_of_nonneg_left hbM hM
  have q3 := mul_nonneg hM hd0
  have q4 := mul_le_mul_of_nonneg_left hdM hM
  have q5 := mul_nonneg hM hf0
  have q6 := mul_le_mul_of_nonneg_left hfM hM
  rcases hs1 with hs1 | hs1 <;> rcases hs2 with hs2 | hs2 <;> rcases hs3 with hs3 | hs3 <;>
    rw [hs1] at h1 <;> rw [hs2] at h2 <;> rw [hs3] at h3 <;> nlinarith

theorem N_le (x y M : ℤ) (h1 : -M ≤ x) (h2 : x ≤ M) (h3 : -M ≤ y) (h4 : y ≤ M) :
    x ^ 2 + x * y + y ^ 2 ≤ 3 * M ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h3),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h1)]

theorem N_nonneg (x y : ℤ) : 0 ≤ x ^ 2 + x * y + y ^ 2 := by
  nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]

theorem N_zero (x y : ℤ) (h : x ^ 2 + x * y + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    have : y ^ 2 ≤ 0 := by nlinarith [sq_nonneg (2 * x + y)]
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg y))
  subst hy
  refine ⟨?_, rfl⟩
  have : x ^ 2 = 0 := by nlinarith
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

theorem three (p M : ℤ) (hp : (M + 1) ^ 2 < p) (a b c d e f : ℤ)
    (ha0 : 0 ≤ a) (haM : a ≤ M) (hb0 : 0 ≤ b) (hbM : b ≤ M)
    (hc0 : 0 ≤ c) (hcM : c ≤ M) (hd0 : 0 ≤ d) (hdM : d ≤ M) (he0 : 0 ≤ e) (heM : e ≤ M)
    (hf0 : 0 ≤ f) (hfM : f ≤ M)
    (h1 : p ∣ (c - a) ^ 2 + (c - a) * (b - d) + (b - d) ^ 2)
    (h2 : p ∣ (e - a) ^ 2 + (e - a) * (b - f) + (b - f) ^ 2)
    (h3 : p ∣ (e - c) ^ 2 + (e - c) * (d - f) + (d - f) ^ 2)
    (hD : p ∣ (c - a) * (f - b) - (e - a) * (d - b))
    (hPQ : ¬ (c = a ∧ d = b)) (hPR : ¬ (e = a ∧ f = b)) (hQR : ¬ (e = c ∧ f = d)) : False := by
  have hM : 0 ≤ M := le_trans ha0 haM
  have hMp : M ^ 2 < p := by nlinarith
  have hp0 : 0 < p := by nlinarith [sq_nonneg M]
  have hD0 : (c - a) * (f - b) - (e - a) * (d - b) = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd hD
    rw [abs_lt]
    constructor
    · have := det_le M a b e f c d ha0 haM hb0 hbM he0 heM hf0 hfM hc0 hcM hd0 hdM
      linarith
    · have := det_le M a b c d e f ha0 haM hb0 hbM hc0 hcM hd0 hdM he0 heM hf0 hfM
      linarith
  have b1 := N_le (c - a) (b - d) M (by linarith) (by linarith) (by linarith) (by linarith)
  have b2 := N_le (e - a) (b - f) M (by linarith) (by linarith) (by linarith) (by linarith)
  have b3 := N_le (e - c) (d - f) M (by linarith) (by linarith) (by linarith) (by linarith)
  have n1 := N_nonneg (c - a) (b - d)
  have n2 := N_nonneg (e - a) (b - f)
  have n3 := N_nonneg (e - c) (d - f)
  have z1 : (c - a) ^ 2 + (c - a) * (b - d) + (b - d) ^ 2 ≠ 0 := by
    intro h
    obtain ⟨u, w⟩ := N_zero _ _ h
    exact hPQ ⟨by linarith, by linarith⟩
  have z2 : (e - a) ^ 2 + (e - a) * (b - f) + (b - f) ^ 2 ≠ 0 := by
    intro h
    obtain ⟨u, w⟩ := N_zero _ _ h
    exact hPR ⟨by linarith, by linarith⟩
  have z3 : (e - c) ^ 2 + (e - c) * (d - f) + (d - f) ^ 2 ≠ 0 := by
    intro h
    obtain ⟨u, w⟩ := N_zero _ _ h
    exact hQR ⟨by linarith, by linarith⟩
  have hid : 4 * ((c - a) ^ 2 + (c - a) * (b - d) + (b - d) ^ 2) *
      ((e - a) ^ 2 + (e - a) * (b - f) + (b - f) ^ 2) =
      (((c - a) ^ 2 + (c - a) * (b - d) + (b - d) ^ 2) +
        ((e - a) ^ 2 + (e - a) * (b - f) + (b - f) ^ 2) -
        ((e - c) ^ 2 + (e - c) * (d - f) + (d - f) ^ 2)) ^ 2 +
      3 * ((c - a) * (f - b) - (e - a) * (d - b)) ^ 2 := by ring
  rw [hD0] at hid
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  obtain ⟨k3, hk3⟩ := h3
  rw [hk1] at b1 n1 z1 hid
  rw [hk2] at b2 n2 z2 hid
  rw [hk3] at b3 n3 z3 hid
  have r1 : 0 < k1 := by
    by_contra hc
    exact z1 (le_antisymm (mul_nonpos_of_nonneg_of_nonpos hp0.le (not_lt.1 hc)) n1)
  have r2 : 0 < k2 := by
    by_contra hc
    exact z2 (le_antisymm (mul_nonpos_of_nonneg_of_nonpos hp0.le (not_lt.1 hc)) n2)
  have r3 : 0 < k3 := by
    by_contra hc
    exact z3 (le_antisymm (mul_nonpos_of_nonneg_of_nonpos hp0.le (not_lt.1 hc)) n3)
  have s1 : k1 < 3 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) hp0.le
    linarith
  have s2 : k2 < 3 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) hp0.le
    linarith
  have s3 : k3 < 3 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) hp0.le
    linarith
  have hid' : p ^ 2 * (4 * k1 * k2) = p ^ 2 * (k1 + k2 - k3) ^ 2 := by linear_combination hid
  have hfin : 4 * k1 * k2 = (k1 + k2 - k3) ^ 2 := mul_left_cancel₀ (by positivity) hid'
  clear hid hid' b1 b2 b3 n1 n2 n3 z1 z2 z3 hk1 hk2 hk3
  interval_cases k1 <;> interval_cases k2 <;> interval_cases k3 <;> omega

theorem dvdN (p : ℕ) (v : ZMod p) (hv : v ^ 2 + v + 1 = 0) (x y : ℤ)
    (h : v * (x : ZMod p) = (y : ZMod p)) : (p : ℤ) ∣ x ^ 2 + x * y + y ^ 2 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [← h]
  linear_combination (x : ZMod p) ^ 2 * hv

theorem dvdDet (p : ℕ) (v : ZMod p) (X1 Y1 X2 Y2 : ℤ)
    (h1 : v * (X1 : ZMod p) = (Y1 : ZMod p)) (h2 : v * (X2 : ZMod p) = (Y2 : ZMod p)) :
    (p : ℤ) ∣ X2 * Y1 - X1 * Y2 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [← h1, ← h2]
  ring

theorem link (p m : ℕ) (v : ZMod p) (P Q : Fin m × Fin m)
    (h : OMA.S_mo_340006.value v P = OMA.S_mo_340006.value v Q) :
    v * ((((Q.1.val : ℤ) - (P.1.val : ℤ) : ℤ)) : ZMod p) =
      ((((P.2.val : ℤ) - (Q.2.val : ℤ) : ℤ)) : ZMod p) := by
  unfold OMA.S_mo_340006.value at h
  push_cast
  linear_combination (-1 : ZMod p) * h

theorem fibre (p M : ℕ) (v : ZMod p) (hv : v ^ 2 + v + 1 = 0) (hp : (M + 1) ^ 2 < p)
    (P Q R : Fin (M + 1) × Fin (M + 1)) (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (h1 : OMA.S_mo_340006.value v P = OMA.S_mo_340006.value v Q)
    (h2 : OMA.S_mo_340006.value v P = OMA.S_mo_340006.value v R) : False := by
  have l1 := link p _ v P Q h1
  have l2 := link p _ v P R h2
  have l3 := link p _ v Q R (h1.symm.trans h2)
  have hD := dvdDet p v _ _ _ _ l1 l2
  have e1 := P.1.isLt
  have e2 := P.2.isLt
  have e3 := Q.1.isLt
  have e4 := Q.2.isLt
  have e5 := R.1.isLt
  have e6 := R.2.isLt
  refine three (p : ℤ) (M : ℤ) (by exact_mod_cast hp) P.1.val P.2.val Q.1.val Q.2.val
    R.1.val R.2.val (by positivity) (by omega) (by positivity) (by omega) (by positivity)
    (by omega) (by positivity) (by omega) (by positivity) (by omega) (by positivity) (by omega)
    (dvdN p v hv _ _ l1) (dvdN p v hv _ _ l2) (dvdN p v hv _ _ l3) ?_ ?_ ?_ ?_
  · convert hD using 1; ring
  · rintro ⟨u, w⟩
    exact hPQ (Prod.ext (Fin.ext (by exact_mod_cast u.symm)) (Fin.ext (by exact_mod_cast w.symm)))
  · rintro ⟨u, w⟩
    exact hPR (Prod.ext (Fin.ext (by exact_mod_cast u.symm)) (Fin.ext (by exact_mod_cast w.symm)))
  · rintro ⟨u, w⟩
    exact hQR (Prod.ext (Fin.ext (by exact_mod_cast u.symm)) (Fin.ext (by exact_mod_cast w.symm)))

theorem inj (p M : ℕ) (v : ZMod p) (hv : v ^ 2 + v + 1 = 0) (hp : 3 * M ^ 2 < p) :
    Function.Injective (OMA.S_mo_340006.value (m := M + 1) v) := by
  intro P Q h
  have l1 := link p _ v P Q h
  have hd := dvdN p v hv _ _ l1
  have e1 := P.1.isLt
  have e2 := P.2.isLt
  have e3 := Q.1.isLt
  have e4 := Q.2.isLt
  have b1 := N_le ((Q.1.val : ℤ) - P.1.val) ((P.2.val : ℤ) - Q.2.val) M
    (by omega) (by omega) (by omega) (by omega)
  have n1 := N_nonneg ((Q.1.val : ℤ) - P.1.val) ((P.2.val : ℤ) - Q.2.val)
  have hp' : (3 * (M : ℤ) ^ 2 < p) := by exact_mod_cast hp
  have hz := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_of_nonneg n1]; linarith)
  obtain ⟨u, w⟩ := N_zero _ _ hz
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

end OMA.W275

theorem OMA.solution : type_of% @OMA.S_mo_340006.main := by
  intro p _ v hv0
  refine ⟨?_, ?_⟩
  · intro A
    unfold OMA.S_mo_340006.pairSums
    constructor
    · intro h a ha b hb c hc d hd hac heq
      have hinj := Finset.card_image_iff.1 (show _ = (A ×ˢ A).card by
        rw [Finset.card_product, ← sq]; exact h)
      have := hinj (x₁ := (a, b)) (x₂ := (c, d)) (by simp [ha, hb]) (by simp [hc, hd])
        (by show v * a + b = v * c + d; linear_combination heq)
      exact hac (congrArg Prod.fst this)
    · intro h
      rw [sq, ← Finset.card_product]
      apply Finset.card_image_of_injOn
      rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hab hcd
      have heq' : v * a + b = v * c + d := heq
      by_cases hac : a = c
      · subst hac
        have : b = d := add_left_cancel heq'
        rw [this]
      · exact absurd (by linear_combination heq') (h a hab.1 b hab.2 c hcd.1 d hcd.2 hac)
  · intro hv3 hv1 m hm hmp
    have hv : v ^ 2 + v + 1 = 0 := by
      have : (v - 1) * (v ^ 2 + v + 1) = 0 := by linear_combination hv3
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h) hv1
      · exact h
    obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
    unfold OMA.S_mo_340006.intervalSums OMA.S_mo_340006.tripleSums
    refine ⟨?_, ?_, ?_⟩
    · have := Finset.card_le_mul_card_image (f := OMA.S_mo_340006.value (m := M + 1) v)
        (Finset.univ : Finset (Fin (M + 1) × Fin (M + 1))) 2 (by
          intro y _
          by_contra hcon
          rw [not_le, Finset.two_lt_card_iff] at hcon
          obtain ⟨P, Q, R, hP, hQ, hR, hPQ, hPR, hQR⟩ := hcon
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP hQ hR
          exact OMA.W275.fibre p M v hv hmp P Q R hPQ hPR hQR (hP.trans hQ.symm)
            (hP.trans hR.symm))
      simpa [Finset.card_univ, sq] using this
    · intro h3
      rw [Finset.card_image_of_injective _ (OMA.W275.inj p M v hv (by simpa using h3))]
      simp [Finset.card_univ, sq]
    · have hsub : (Finset.univ.image fun a : Fin (M + 1) × Fin (M + 1) × Fin (M + 1) =>
          v ^ 2 * (a.1.val : ZMod p) + v * a.2.1.val + a.2.2.val) ⊆
          (Finset.univ.image fun i : Fin (2 * (M + 1) - 1) × Fin (2 * (M + 1) - 1) =>
            v * ((i.1.val : ZMod p) - M) + ((i.2.val : ZMod p) - M)) := by
        intro y hy
        rw [Finset.mem_image] at hy ⊢
        obtain ⟨⟨a, b, c⟩, _, rfl⟩ := hy
        have ea := a.isLt
        have eb := b.isLt
        have ec := c.isLt
        refine ⟨(⟨b.val + M - a.val, by omega⟩, ⟨c.val + M - a.val, by omega⟩),
          Finset.mem_univ _, ?_⟩
        simp only
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        linear_combination (-(a.val : ZMod p)) * hv
      refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
      simp [Finset.card_univ, sq]

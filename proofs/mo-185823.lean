import OMAStatements.S_mo_185823
import Mathlib

/-!
All parts are identities in a noncommutative ring, obtained by multiplying the defining
relations of two-sided inverses on the left or on the right. The only extra ingredient is
that inverses of commuting invertible elements commute.
-/

theorem OMA.solution : type_of% @OMA.S_mo_185823.main := by
  have comm : ∀ {R : Type} [Ring R] (a b c d : R), a * b = 1 → b * a = 1 → c * d = 1 →
      d * c = 1 → a * c = c * a → b * d = d * b := by
    intro R _ a b c d hab hba hcd hdc hac
    have hbc : b * c = c * b := by
      calc b * c = b * c * (a * b) := by rw [hab, mul_one]
        _ = b * (c * a) * b := by simp only [mul_assoc]
        _ = b * (a * c) * b := by rw [hac]
        _ = c * b := by rw [← mul_assoc b a c, hba, one_mul]
    calc b * d = d * c * (b * d) := by rw [hdc, one_mul]
      _ = d * (c * b) * d := by simp only [mul_assoc]
      _ = d * (b * c) * d := by rw [hbc]
      _ = d * b := by simp only [mul_assoc, hcd, mul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F 𝒜 _ _ ι hsub hc s t A Rs Rt hs ht
    obtain ⟨hs1, hs2⟩ := hs
    obtain ⟨ht1, ht2⟩ := ht
    refine ⟨?_, ?_⟩
    · calc Rs - Rt = Rs * ((ι t - A) * Rt) - Rs * (ι s - A) * Rt := by
            rw [ht1, hs2, mul_one, one_mul]
        _ = Rs * (ι t - ι s) * Rt := by noncomm_ring
        _ = ι (t - s) * (Rs * Rt) := by
            rw [← hsub t s, ← hc (t - s) Rs, mul_assoc (ι (t - s)) Rs Rt]
    · have hcA := hc s A
      have hcB := hc t A
      have hcC := hc t (ι s)
      have hXY : (ι s - A) * (ι t - A) = (ι t - A) * (ι s - A) := by
        calc (ι s - A) * (ι t - A) = ι s * ι t - ι s * A - A * ι t + A * A := by noncomm_ring
          _ = ι t * ι s - ι t * A - A * ι s + A * A := by rw [hcA, hcB, hcC]; abel
          _ = (ι t - A) * (ι s - A) := by noncomm_ring
      exact comm _ _ _ _ hs1 hs2 ht1 ht2 hXY
  · intro F 𝒜 _ _ ι s A B RsA RsB hA hB
    obtain ⟨hA1, hA2⟩ := hA
    obtain ⟨hB1, hB2⟩ := hB
    refine ⟨?_, ?_⟩
    · calc RsA - RsB = RsA * ((ι s - B) * RsB) - RsA * (ι s - A) * RsB := by
            rw [hB1, hA2, mul_one, one_mul]
        _ = RsA * (A - B) * RsB := by noncomm_ring
    · calc RsA - RsB = RsB * (ι s - B) * RsA - RsB * ((ι s - A) * RsA) := by
            rw [hB2, hA1, one_mul, mul_one]
        _ = RsB * (A - B) * RsA := by noncomm_ring
  · intro F 𝒜 _ _ ι hsub hc R s₀ B hR _ hB1 hB2 s
    have e : ι s - (ι s₀ - B) = ι (s - s₀) + B := by rw [hsub]; abel
    have hneg : ι (s - s₀) = -ι (s₀ - s) := by rw [hsub, hsub]; abel
    show (ι s - (ι s₀ - B)) * R s = 1 ∧ R s * (ι s - (ι s₀ - B)) = 1
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [add_mul]
      calc ι (s - s₀) * R s + B * R s = ι (s - s₀) * (B * R s₀ * R s) + B * R s := by
            rw [hB2, one_mul]
        _ = B * (ι (s - s₀) * (R s₀ * R s)) + B * R s := by
            rw [← mul_assoc B (ι (s - s₀)), ← hc (s - s₀) B]; simp only [mul_assoc]
        _ = B * (R s₀ - R s) + B * R s := by rw [hR s₀ s]
        _ = 1 := by rw [mul_sub, hB2, sub_add_cancel]
    · rw [mul_add]
      calc R s * ι (s - s₀) + R s * B = -(ι (s₀ - s) * (R s * R s₀)) * B + R s * B := by
            rw [← hc (s - s₀) (R s), hneg, neg_mul, neg_mul, mul_assoc (ι (s₀ - s)),
              mul_assoc (R s), hB1, mul_one]
        _ = -(R s - R s₀) * B + R s * B := by rw [hR s s₀]
        _ = 1 := by rw [neg_mul, sub_mul, hB1]; abel
  · intro F 𝒜 _ _ ι R hc hR hcomm
    have key1 : ∀ s t (x : 𝒜), R s * x = 0 → R t * x = 0 := by
      intro s t x h
      calc R t * x = R s * x - (R s - R t) * x := by noncomm_ring
        _ = 0 := by
            rw [h, hR s t, hcomm s t, mul_assoc (ι (t - s)), mul_assoc (R t), h, mul_zero,
              mul_zero, sub_zero]
    have key2 : ∀ s t (y : 𝒜), (∃ x, R s * x = y) → ∃ x, R t * x = y := by
      rintro s t y ⟨x, hx⟩
      refine ⟨x - ι (s - t) * (R s * x), ?_⟩
      rw [← hx]
      calc R t * (x - ι (s - t) * (R s * x))
          = R t * x - R t * ι (s - t) * (R s * x) := by
            rw [mul_sub, mul_assoc (R t) (ι (s - t))]
        _ = R t * x - ι (s - t) * (R t * R s) * x := by
            rw [← hc (s - t) (R t)]; simp only [mul_assoc]
        _ = R s * x := by rw [← hR t s]; noncomm_ring
    exact ⟨fun s t x => ⟨key1 s t x, key1 t s x⟩, fun s t y => ⟨key2 s t y, key2 t s y⟩⟩
  · intro F 𝒜 _ _ ι h1 hsub hmul hc s lam mu A Rs v g hs
    obtain ⟨hs1, hs2⟩ := hs
    refine ⟨?_, ?_, ?_⟩
    · intro hAv hne
      have e1 : (ι s - A) * v = ι (s - lam) * v := by rw [sub_mul, hAv, hsub, sub_mul]
      have e2 : v = ι (s - lam) * (Rs * v) := by
        calc v = Rs * ((ι s - A) * v) := by rw [← mul_assoc Rs (ι s - A), hs2, one_mul]
          _ = ι (s - lam) * (Rs * v) := by
              rw [e1, ← mul_assoc Rs (ι (s - lam)), ← hc (s - lam) Rs,
                mul_assoc (ι (s - lam)) Rs v]
      calc Rs * v = ι ((s - lam)⁻¹ * (s - lam)) * (Rs * v) := by
            rw [inv_mul_cancel₀ (sub_ne_zero.mpr hne), h1, one_mul]
        _ = ι (s - lam)⁻¹ * v := by rw [hmul, mul_assoc, ← e2]
    · intro hRv hmu
      have e1 : v = ι mu * ((ι s - A) * v) := by
        calc v = (ι s - A) * (Rs * v) := by rw [← mul_assoc (ι s - A) Rs, hs1, one_mul]
          _ = ι mu * ((ι s - A) * v) := by
              rw [hRv, ← mul_assoc (ι s - A) (ι mu), ← hc mu (ι s - A),
                mul_assoc (ι mu) (ι s - A) v]
      have e2 : (ι s - A) * v = ι mu⁻¹ * v := by
        calc (ι s - A) * v = ι (mu⁻¹ * mu) * ((ι s - A) * v) := by
              rw [inv_mul_cancel₀ hmu, h1, one_mul]
          _ = ι mu⁻¹ * v := by rw [hmul, mul_assoc, ← e1]
      calc A * v = ι s * v - (ι s - A) * v := by noncomm_ring
        _ = ι (s - mu⁻¹) * v := by rw [e2, hsub, sub_mul]
    · intro hgA hgι
      have hgX : g * (ι s - A) = (ι s - A) * g := by rw [mul_sub, sub_mul, hgι, hgA]
      calc g * Rs = Rs * (ι s - A) * g * Rs := by rw [hs2, one_mul]
        _ = Rs * (g * (ι s - A)) * Rs := by rw [hgX]; simp only [mul_assoc]
        _ = Rs * g := by simp only [mul_assoc, hs1, mul_one]
  · intro F 𝒜 _ _ ι h1 hmul hc s A Rs n hs0 hs
    obtain ⟨hs1, hs2⟩ := hs
    have key : ∀ k : ℕ, (ι s - A) * OMA.S_mo_185823.neumannSum ι s A k =
        1 - ι (s⁻¹ ^ k) * A ^ k := by
      intro k
      induction k with
      | zero => rw [OMA.S_mo_185823.neumannSum, mul_zero, pow_zero, pow_zero, h1, mul_one,
          sub_self]
      | succ k ih =>
        have e : ι s * ι (s⁻¹ ^ (k + 1)) = ι (s⁻¹ ^ k) := by
          rw [← hmul, pow_succ, mul_comm (s⁻¹ ^ k), ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
        have e2 : (ι s - A) * (ι (s⁻¹ ^ (k + 1)) * A ^ k) =
            ι (s⁻¹ ^ k) * A ^ k - ι (s⁻¹ ^ (k + 1)) * A ^ (k + 1) := by
          rw [sub_mul, ← mul_assoc (ι s), e, ← mul_assoc A, ← hc (s⁻¹ ^ (k + 1)) A,
            mul_assoc (ι (s⁻¹ ^ (k + 1))) A, ← pow_succ']
        rw [OMA.S_mo_185823.neumannSum, mul_add, ih, e2]
        abel
    have hAX : A * (ι s - A) = (ι s - A) * A := by rw [mul_sub, sub_mul, ← hc s A]
    have hRA : Rs * A = A * Rs := by
      symm
      calc A * Rs = Rs * (ι s - A) * A * Rs := by rw [hs2, one_mul]
        _ = Rs * (A * (ι s - A)) * Rs := by rw [hAX]; simp only [mul_assoc]
        _ = Rs * A := by simp only [mul_assoc, hs1, mul_one]
    have hRAn : Rs * A ^ n = A ^ n * Rs := (Commute.pow_right hRA n).eq
    refine ⟨key n, ?_⟩
    calc Rs = Rs * ((ι s - A) * OMA.S_mo_185823.neumannSum ι s A n) +
          Rs * (ι (s⁻¹ ^ n) * A ^ n) := by rw [key n, mul_sub, mul_one]; abel
      _ = OMA.S_mo_185823.neumannSum ι s A n + ι (s⁻¹ ^ n) * (A ^ n * Rs) := by
          rw [← mul_assoc Rs (ι s - A), hs2, one_mul, ← mul_assoc Rs (ι (s⁻¹ ^ n)),
            ← hc (s⁻¹ ^ n) Rs, mul_assoc (ι (s⁻¹ ^ n)) Rs, hRAn]
  · intro F 𝒜 _ _ ι conj star hneg hc hs1 hsmul hssub hsneg hsι i A Rm hconj hA hR
    obtain ⟨hR1, hR2⟩ := hR
    have hX : ι (-i) - A = -(A + ι i) := by rw [hneg]; abel
    have hP1 : (A + ι i) * Rm = -1 := by
      rw [hX, neg_mul] at hR1
      calc (A + ι i) * Rm = -(-((A + ι i) * Rm)) := (neg_neg _).symm
        _ = -1 := by rw [hR1]
    have hP2 : Rm * (A + ι i) = -1 := by
      rw [hX, mul_neg] at hR2
      calc Rm * (A + ι i) = -(-(Rm * (A + ι i))) := (neg_neg _).symm
        _ = -1 := by rw [hR2]
    have hsιi : star (ι (-i)) = ι i := by rw [hneg, hsneg, hsι, hconj, hneg, neg_neg]
    have hsX : star (ι (-i) - A) = ι i - A := by rw [hssub, hsιi, hA]
    have hS1 : (A - ι i) * star Rm = -1 := by
      have h := congrArg star hR2
      rw [hsmul, hsX, hs1] at h
      calc (A - ι i) * star Rm = -((ι i - A) * star Rm) := by noncomm_ring
        _ = -1 := by rw [h]
    have hS2 : star Rm * (A - ι i) = -1 := by
      have h := congrArg star hR1
      rw [hsmul, hsX, hs1] at h
      calc star Rm * (A - ι i) = -(star Rm * (ι i - A)) := by noncomm_ring
        _ = -1 := by rw [h]
    have hcA := hc i A
    have hPM : (A + ι i) * (A - ι i) = (A - ι i) * (A + ι i) := by
      calc (A + ι i) * (A - ι i) = A * A - A * ι i + ι i * A - ι i * ι i := by noncomm_ring
        _ = A * A - ι i * ι i := by rw [hcA]; abel
        _ = A * A + A * ι i - ι i * A - ι i * ι i := by rw [hcA]; abel
        _ = (A - ι i) * (A + ι i) := by noncomm_ring
    have hRS : Rm * star Rm = star Rm * Rm := by
      refine comm (-(A + ι i)) Rm (-(A - ι i)) (star Rm) ?_ ?_ ?_ ?_ ?_
      · rw [neg_mul, hP1, neg_neg]
      · rw [mul_neg, hP2, neg_neg]
      · rw [neg_mul, hS1, neg_neg]
      · rw [mul_neg, hS2, neg_neg]
      · rw [neg_mul_neg, neg_mul_neg, hPM]
    have hstarU : star (OMA.S_mo_185823.cayleyTransform ι i A Rm) =
        -star Rm * (A + ι i) := by
      show star ((A - ι i) * -Rm) = -star Rm * (A + ι i)
      rw [hsmul, hsneg, hssub, hA, hsι, hconj, hneg, sub_neg_eq_add]
    rw [hstarU]
    show (A - ι i) * -Rm * (-star Rm * (A + ι i)) = 1 ∧
      -star Rm * (A + ι i) * ((A - ι i) * -Rm) = 1
    refine ⟨?_, ?_⟩
    · calc (A - ι i) * -Rm * (-star Rm * (A + ι i))
          = (A - ι i) * (Rm * star Rm) * (A + ι i) := by noncomm_ring
        _ = (A - ι i) * star Rm * (Rm * (A + ι i)) := by rw [hRS]; simp only [mul_assoc]
        _ = 1 := by rw [hS1, hP2, neg_one_mul, neg_neg]
    · calc -star Rm * (A + ι i) * ((A - ι i) * -Rm)
          = star Rm * ((A + ι i) * (A - ι i)) * Rm := by noncomm_ring
        _ = star Rm * (A - ι i) * ((A + ι i) * Rm) := by rw [hPM]; simp only [mul_assoc]
        _ = 1 := by rw [hS2, hP1, neg_one_mul, neg_neg]

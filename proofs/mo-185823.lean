import OMAStatements.S_mo_185823
import Mathlib.Tactic

open OMA.S_mo_185823 in
/-- Elementary noncommutative ring manipulations with two-sided inverses (resolvent identities). -/
theorem OMA.solution : type_of% @OMA.S_mo_185823.main := by
  have inv_comm : ∀ {𝒜 : Type} [Ring 𝒜] (a b x y : 𝒜), a * x = 1 → x * a = 1 → b * y = 1 →
      y * b = 1 → a * b = b * a → x * y = y * x := by
    intro 𝒜 _ a b x y hax hxa hby hyb hab
    calc x * y = x * y * ((a * b) * (y * x)) := by
          rw [show a * b * (y * x) = 1 by rw [mul_assoc, ← mul_assoc b, hby, one_mul, hax], mul_one]
      _ = (x * y * (b * a)) * (y * x) := by rw [hab]; simp only [mul_assoc]
      _ = y * x := by
          rw [show x * y * (b * a) = 1 by rw [mul_assoc, ← mul_assoc y, hyb, one_mul, hxa], one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F 𝒜 _ _ ι hsub hcomm s t A Rs Rt ⟨hs1, hs2⟩ ⟨ht1, ht2⟩
    refine ⟨?_, ?_⟩
    · calc Rs - Rt = Rs * (ι t - A) * Rt - Rs * (ι s - A) * Rt := by
            rw [mul_assoc, ht1, mul_one, hs2, one_mul]
        _ = Rs * (ι (t - s)) * Rt := by rw [hsub]; noncomm_ring
        _ = ι (t - s) * (Rs * Rt) := by rw [← mul_assoc, hcomm (t - s) Rs]
    · apply inv_comm (ι s - A) (ι t - A) Rs Rt hs1 hs2 ht1 ht2
      have h1 := hcomm s (ι t)
      have h2 := hcomm s A
      have h3 := hcomm t A
      simp only [mul_sub, sub_mul, h1, h2, h3]
      abel
  · intro F 𝒜 _ _ ι s A B RsA RsB ⟨hA1, hA2⟩ ⟨hB1, hB2⟩
    refine ⟨?_, ?_⟩
    · calc RsA - RsB = RsA * (ι s - B) * RsB - RsA * (ι s - A) * RsB := by
            rw [mul_assoc RsA (ι s - B) RsB, hB1, mul_one, hA2, one_mul]
        _ = RsA * (A - B) * RsB := by noncomm_ring
    · calc RsA - RsB = RsB * (ι s - B) * RsA - RsB * (ι s - A) * RsA := by
            rw [mul_assoc RsB (ι s - A) RsA, hA1, mul_one, hB2, one_mul]
        _ = RsB * (A - B) * RsA := by noncomm_ring
  · intro F 𝒜 _ _ ι hsub hcomm R s₀ B hres hc hB1 hB2 s
    constructor
    · calc (ι s - (ι s₀ - B)) * R s = B * R s + ι (s - s₀) * R s := by rw [hsub]; noncomm_ring
        _ = B * R s + B * (ι (s - s₀) * (R s₀ * R s)) := by
            congr 1
            rw [← mul_assoc B, ← hcomm, mul_assoc, ← mul_assoc B, hB2, one_mul]
        _ = B * R s + B * (R s₀ - R s) := by rw [hres]
        _ = 1 := by rw [mul_sub, hB2]; abel
    · calc R s * (ι s - (ι s₀ - B)) = R s * B + ι (s - s₀) * R s := by
            rw [hcomm (s - s₀) (R s), hsub]; noncomm_ring
        _ = R s * B + ι (s - s₀) * (R s₀ * R s) * B := by
            congr 1
            rw [hc s, mul_assoc, mul_assoc, hB1, mul_one]
        _ = R s * B + (R s₀ - R s) * B := by rw [hres]
        _ = 1 := by rw [sub_mul, hB1]; abel
  · intro F 𝒜 _ _ ι R hcomm hres hc
    have key : ∀ s t x, R s * x = 0 → R t * x = 0 := by
      intro s t x h
      have e : R t = R s - ι (t - s) * (R t * R s) := by rw [← hc s t, ← hres]; abel
      rw [e, sub_mul, mul_assoc, mul_assoc, h]
      simp
    have key2 : ∀ s t y, (∃ x, R s * x = y) → ∃ x, R t * x = y := by
      rintro s t y ⟨x, rfl⟩
      refine ⟨(1 + ι (t - s) * R s) * x, ?_⟩
      have e : R s = R t * (1 + ι (t - s) * R s) := by
        rw [mul_add, mul_one, ← mul_assoc (R t), ← hcomm, mul_assoc, ← hc s t, ← hres]
        abel
      rw [← mul_assoc, ← e]
    exact ⟨fun s t x => ⟨key s t x, key t s x⟩, fun s t y => ⟨key2 s t y, key2 t s y⟩⟩
  · intro F 𝒜 _ _ ι h1 hsub hmul hcomm s lam mu A Rs v g ⟨hR1, hR2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hAv hne
      have e1 : (ι s - A) * v = ι (s - lam) * v := by rw [sub_mul, hAv, hsub, sub_mul]
      calc Rs * v = ι ((s - lam)⁻¹ * (s - lam)) * (Rs * v) := by
            rw [inv_mul_cancel₀ (sub_ne_zero.mpr hne), h1, one_mul]
        _ = ι ((s - lam)⁻¹) * (Rs * (ι (s - lam) * v)) := by
            rw [hmul, mul_assoc, ← mul_assoc Rs, ← hcomm (s - lam) Rs, mul_assoc]
        _ = ι ((s - lam)⁻¹) * v := by rw [← e1, ← mul_assoc Rs, hR2, one_mul]
    · intro hRv hmu
      have e2 : v = ι mu * ((ι s - A) * v) := by
        calc v = (ι s - A) * (Rs * v) := by rw [← mul_assoc, hR1, one_mul]
          _ = (ι s - A) * (ι mu * v) := by rw [hRv]
          _ = ι mu * ((ι s - A) * v) := by
              rw [← mul_assoc, ← mul_assoc, hcomm mu (ι s - A)]
      have e3 : (ι s - A) * v = ι mu⁻¹ * v := by
        calc (ι s - A) * v = ι (mu⁻¹ * mu) * ((ι s - A) * v) := by
              rw [inv_mul_cancel₀ hmu, h1, one_mul]
          _ = ι mu⁻¹ * v := by rw [hmul, mul_assoc, ← e2]
      calc A * v = ι s * v - (ι s - A) * v := by noncomm_ring
        _ = ι (s - mu⁻¹) * v := by rw [e3, hsub, sub_mul]
    · intro hgA hgc
      have ha : g * (ι s - A) = (ι s - A) * g := by rw [mul_sub, sub_mul, hgc, hgA]
      calc g * Rs = Rs * (ι s - A) * g * Rs := by rw [hR2, one_mul]
        _ = Rs * (g * (ι s - A)) * Rs := by rw [ha, mul_assoc Rs]
        _ = Rs * g := by rw [mul_assoc, mul_assoc, hR1, mul_one]
  · intro F 𝒜 _ _ ι h1 hmul hcomm s A Rs n hs ⟨hR1, hR2⟩
    have key : ∀ n, (ι s - A) * neumannSum ι s A n = 1 - ι (s⁻¹ ^ n) * A ^ n := by
      intro n
      induction n with
      | zero => simp [neumannSum, h1]
      | succ n ih =>
        have hc1 : ι s * ι (s⁻¹ ^ (n + 1)) = ι (s⁻¹ ^ n) := by
          rw [← hmul, pow_succ, mul_comm s, mul_assoc, inv_mul_cancel₀ hs, mul_one]
        have hc2 : A * ι (s⁻¹ ^ (n + 1)) = ι (s⁻¹ ^ (n + 1)) * A := (hcomm _ A).symm
        calc (ι s - A) * neumannSum ι s A (n + 1)
            = (ι s - A) * neumannSum ι s A n +
              (ι s * ι (s⁻¹ ^ (n + 1)) * A ^ n - A * ι (s⁻¹ ^ (n + 1)) * A ^ n) := by
              rw [neumannSum]; noncomm_ring
          _ = 1 - ι (s⁻¹ ^ (n + 1)) * A ^ (n + 1) := by
              rw [ih, hc1, hc2, pow_succ' A n]; noncomm_ring
    refine ⟨key n, ?_⟩
    have hAa : A * (ι s - A) = (ι s - A) * A := by rw [mul_sub, sub_mul, hcomm s A]
    have hAR : A * Rs = Rs * A := by
      calc A * Rs = Rs * (ι s - A) * A * Rs := by rw [hR2, one_mul]
        _ = Rs * (A * (ι s - A)) * Rs := by rw [hAa, mul_assoc Rs]
        _ = Rs * A := by rw [mul_assoc, mul_assoc, hR1, mul_one]
    have hAnR : A ^ n * Rs = Rs * A ^ n := ((show Commute A Rs from hAR).pow_left n)
    have hN : neumannSum ι s A n = Rs * ((ι s - A) * neumannSum ι s A n) := by
      rw [← mul_assoc, hR2, one_mul]
    rw [hN, key n, hAnR, mul_sub, mul_one, ← mul_assoc Rs (ι (s⁻¹ ^ n)) (A ^ n),
      ← hcomm (s⁻¹ ^ n) Rs]
    noncomm_ring
  · intro F 𝒜 _ _ ι conj star hneg hcomm hs1 hsmul hssub hsneg hsι i A Rm hci hsA ⟨hR1, hR2⟩
    have hR1' : (-ι i - A) * Rm = 1 := by rw [← hneg]; exact hR1
    have hR2' : Rm * (-ι i - A) = 1 := by rw [← hneg]; exact hR2
    have hs : star Rm * (ι i - A) = 1 := by
      have h := congrArg star hR1
      rw [hsmul, hs1, hneg, hssub, hsneg, hsι, hci, hneg, neg_neg, hsA] at h
      exact h
    have hs' : (ι i - A) * star Rm = 1 := by
      have h := congrArg star hR2
      rw [hsmul, hs1, hneg, hssub, hsneg, hsι, hci, hneg, neg_neg, hsA] at h
      exact h
    have hMs : star (A - ι i) = A + ι i := by
      rw [hssub, hsA, hsι, hci, hneg, sub_neg_eq_add]
    have hcm : (-ι i - A) * (ι i - A) = (ι i - A) * (-ι i - A) := by
      have := hcomm i A
      simp only [sub_mul, mul_sub, neg_mul, mul_neg, this]
      abel
    have hc : Rm * star Rm = star Rm * Rm := inv_comm _ _ _ _ hR1' hR2' hs' hs hcm
    unfold cayleyTransform
    rw [hsmul, hsneg Rm, hMs]
    constructor
    · calc (A - ι i) * -Rm * (-star Rm * (A + ι i))
          = (ι i - A) * (star Rm * Rm) * (-ι i - A) := by rw [← hc]; noncomm_ring
        _ = 1 := by rw [← mul_assoc, hs', one_mul, hR2']
    · calc -star Rm * (A + ι i) * ((A - ι i) * -Rm)
          = star Rm * ((ι i - A) * (-ι i - A)) * Rm := by rw [← hcm]; noncomm_ring
        _ = 1 := by rw [← mul_assoc, hs, one_mul, hR1']

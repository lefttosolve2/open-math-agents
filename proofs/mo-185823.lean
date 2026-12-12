import OMAStatements.S_mo_185823
import Mathlib

theorem OMA.inv_comm {𝒜 : Type} [Ring 𝒜] {a x y : 𝒜} (h1 : a * x = 1) (h2 : x * a = 1)
    (h : a * y = y * a) : x * y = y * x := by
  calc x * y = x * y * (a * x) := by rw [h1, mul_one]
    _ = x * (y * a) * x := by simp only [mul_assoc]
    _ = x * (a * y) * x := by rw [h]
    _ = (x * a) * y * x := by simp only [mul_assoc]
    _ = y * x := by rw [h2, one_mul]

theorem OMA.four {𝒜 : Type} [Ring 𝒜] {P Q X Y : 𝒜} (h1 : P * X = 1) (h2 : X * P = 1)
    (h3 : Q * Y = 1) (h4 : Y * Q = 1) (hPQ : P * Q = Q * P) :
    Q * X * (Y * P) = 1 ∧ Y * P * (Q * X) = 1 := by
  have hXQ : X * Q = Q * X := OMA.inv_comm h1 h2 hPQ
  have hXY : Y * X = X * Y := OMA.inv_comm h3 h4 hXQ.symm
  constructor
  · calc Q * X * (Y * P) = Q * (X * Y) * P := by simp only [mul_assoc]
      _ = (Q * Y) * (X * P) := by rw [← hXY]; simp only [mul_assoc]
      _ = 1 := by rw [h3, h2, one_mul]
  · calc Y * P * (Q * X) = Y * (P * Q) * X := by simp only [mul_assoc]
      _ = (Y * Q) * (P * X) := by rw [hPQ]; simp only [mul_assoc]
      _ = 1 := by rw [h4, h1, one_mul]

theorem OMA.comm_sub {F 𝒜 : Type} [Ring 𝒜] (ι : F → 𝒜) (hc : ∀ c x, ι c * x = x * ι c)
    (s t : F) (A : 𝒜) : (ι s - A) * (ι t - A) = (ι t - A) * (ι s - A) := by
  rw [mul_sub, sub_mul, sub_mul, mul_sub, sub_mul, sub_mul, hc s (ι t), hc s A, hc t A]
  abel

theorem OMA.solution : type_of% @OMA.S_mo_185823.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F 𝒜 _ _ ι hsub hc s t A Rs Rt hs ht
    obtain ⟨h1, h2⟩ := hs
    obtain ⟨h3, h4⟩ := ht
    constructor
    · calc Rs - Rt = Rs * ((ι t - A) * Rt) - (Rs * (ι s - A)) * Rt := by
            rw [h3, h2, mul_one, one_mul]
        _ = Rs * (ι t - ι s) * Rt := by noncomm_ring
        _ = Rs * ι (t - s) * Rt := by rw [hsub]
        _ = ι (t - s) * (Rs * Rt) := by rw [← hc (t - s) Rs, mul_assoc]
    · have hst : Rt * (ι s - A) = (ι s - A) * Rt :=
        OMA.inv_comm h3 h4 (OMA.comm_sub ι hc t s A)
      exact OMA.inv_comm h1 h2 hst.symm
  · intro F 𝒜 _ _ ι s A B RsA RsB hA hB
    obtain ⟨hA1, hA2⟩ := hA
    obtain ⟨hB1, hB2⟩ := hB
    constructor
    · calc RsA - RsB = RsA * ((ι s - B) * RsB) - (RsA * (ι s - A)) * RsB := by
            rw [hB1, hA2, mul_one, one_mul]
        _ = RsA * (A - B) * RsB := by noncomm_ring
    · calc RsA - RsB = (RsB * (ι s - B)) * RsA - RsB * ((ι s - A) * RsA) := by
            rw [hB2, hA1, mul_one, one_mul]
        _ = RsB * (A - B) * RsA := by noncomm_ring
  · intro F 𝒜 _ _ ι hsub hc R s₀ B hres hcomm hB1 hB2 s
    unfold OMA.S_mo_185823.isResolvent
    have e := hres s₀ s
    have e' : R s₀ - R s = ι (s - s₀) * (R s * R s₀) := by rw [e, hcomm s]
    constructor
    · calc (ι s - (ι s₀ - B)) * R s = ι (s - s₀) * R s + B * R s := by
            rw [hsub]; noncomm_ring
        _ = B * (ι (s - s₀) * (R s₀ * R s)) + B * R s := by
            rw [← mul_assoc B, ← hc (s - s₀) B, mul_assoc (ι (s - s₀)) B,
              ← mul_assoc B (R s₀), hB2, one_mul]
        _ = B * (R s₀ - R s) + B * R s := by rw [e]
        _ = 1 := by rw [mul_sub, hB2]; abel
    · calc R s * (ι s - (ι s₀ - B)) = (ι s - ι s₀) * R s + R s * B := by
            rw [sub_mul, hc s (R s), hc s₀ (R s)]; noncomm_ring
        _ = ι (s - s₀) * (R s * R s₀) * B + R s * B := by
            rw [← hsub, mul_assoc (ι (s - s₀)), mul_assoc (R s), hB1, mul_one]
        _ = (R s₀ - R s) * B + R s * B := by rw [e']
        _ = 1 := by rw [sub_mul, hB1]; abel
  · intro F 𝒜 _ _ ι R hc hres hcomm
    have kerK : ∀ s t x, R s * x = 0 → R t * x = 0 := by
      intro s t x h
      have hRt : R t = R s - ι (t - s) * (R t * R s) := by
        rw [← hcomm s t, ← hres s t]; abel
      rw [hRt, sub_mul, h, mul_assoc (ι (t - s)), mul_assoc (R t), h, mul_zero, mul_zero,
        sub_zero]
    have imK : ∀ s t y, (∃ x, R s * x = y) → (∃ x, R t * x = y) := by
      rintro s t y ⟨x, rfl⟩
      refine ⟨(1 + ι (t - s) * R s) * x, ?_⟩
      have hRs : R s = R t * (1 + ι (t - s) * R s) := by
        rw [mul_add, mul_one, ← mul_assoc (R t), ← hc (t - s) (R t), mul_assoc (ι (t - s)),
          ← hcomm s t, ← hres s t]
        abel
      rw [← mul_assoc, ← hRs]
    exact ⟨fun s t x => ⟨kerK s t x, kerK t s x⟩, fun s t y => ⟨imK s t y, imK t s y⟩⟩
  · intro F 𝒜 _ _ ι h1 hsub hmul hc s lam mu A Rs v g hR
    obtain ⟨hR1, hR2⟩ := hR
    refine ⟨?_, ?_, ?_⟩
    · intro hv hne
      have e1 : (ι s - A) * v = ι (s - lam) * v := by rw [sub_mul, hv, hsub, sub_mul]
      have e2 : v = ι (s - lam) * (Rs * v) := by
        calc v = Rs * (ι s - A) * v := by rw [hR2, one_mul]
          _ = Rs * (ι (s - lam) * v) := by rw [mul_assoc, e1]
          _ = _ := by rw [← mul_assoc, ← hc (s - lam) Rs, mul_assoc]
      calc Rs * v = ι 1 * (Rs * v) := by rw [h1, one_mul]
        _ = ι ((s - lam)⁻¹ * (s - lam)) * (Rs * v) := by
            rw [inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
        _ = ι (s - lam)⁻¹ * v := by rw [hmul, mul_assoc, ← e2]
    · intro hv hmu
      have e2 : v = ι mu * ((ι s - A) * v) := by
        calc v = (ι s - A) * Rs * v := by rw [hR1, one_mul]
          _ = (ι s - A) * (ι mu * v) := by rw [mul_assoc, hv]
          _ = _ := by rw [← mul_assoc, ← hc mu (ι s - A), mul_assoc]
      have e3 : ι mu⁻¹ * v = (ι s - A) * v := by
        calc ι mu⁻¹ * v = ι mu⁻¹ * (ι mu * ((ι s - A) * v)) := by rw [← e2]
          _ = ι (mu⁻¹ * mu) * ((ι s - A) * v) := by rw [hmul, mul_assoc]
          _ = _ := by rw [inv_mul_cancel₀ hmu, h1, one_mul]
      rw [hsub, sub_mul, e3, sub_mul]
      abel
    · intro hgA hgι
      have hg : (ι s - A) * g = g * (ι s - A) := by rw [mul_sub, sub_mul, hgι, hgA]
      exact (OMA.inv_comm hR1 hR2 hg).symm
  · intro F 𝒜 _ _ ι h1 hmul hc s A Rs n hs hR
    obtain ⟨hR1, hR2⟩ := hR
    have key : ∀ n, (ι s - A) * OMA.S_mo_185823.neumannSum ι s A n
        = 1 - ι (s⁻¹ ^ n) * A ^ n := by
      intro n
      induction n with
      | zero => simp [OMA.S_mo_185823.neumannSum, h1]
      | succ k ih =>
        rw [OMA.S_mo_185823.neumannSum, mul_add, ih]
        have hs' : ι s * ι (s⁻¹ ^ (k + 1)) = ι (s⁻¹ ^ k) := by
          rw [← hmul, pow_succ, ← mul_assoc, mul_comm s, mul_assoc, mul_inv_cancel₀ hs,
            mul_one]
        rw [sub_mul, ← mul_assoc (ι s), hs', ← mul_assoc A, ← hc (s⁻¹ ^ (k + 1)) A,
          mul_assoc (ι (s⁻¹ ^ (k + 1))), ← pow_succ']
        abel
    refine ⟨key n, ?_⟩
    have hRA : Rs * A = A * Rs := OMA.inv_comm hR1 hR2 (by rw [sub_mul, mul_sub, hc s A])
    have hRAn : Rs * A ^ n = A ^ n * Rs := ((Commute.pow_right hRA n) : _)
    calc Rs = Rs * ((ι s - A) * OMA.S_mo_185823.neumannSum ι s A n)
          + Rs * (ι (s⁻¹ ^ n) * A ^ n) := by rw [key n, mul_sub, mul_one]; abel
      _ = _ := by
          rw [← mul_assoc Rs (ι s - A), hR2, one_mul, ← mul_assoc Rs, ← hc (s⁻¹ ^ n) Rs,
            mul_assoc (ι (s⁻¹ ^ n)), hRAn]
  · intro F 𝒜 _ _ ι conj star hneg hc hs1 hsmul hssub hsneg hsι i A Rm hci hsA hR
    obtain ⟨hR1, hR2⟩ := hR
    rw [hneg] at hR1 hR2
    have hst : star (-ι i - A) = ι i - A := by
      rw [hssub, hsneg, hsι, hci, hneg, neg_neg, hsA]
    have hS1 : (ι i - A) * star Rm = 1 := by
      have := congrArg star hR2
      rw [hsmul, hs1, hst] at this
      exact this
    have hS2 : star Rm * (ι i - A) = 1 := by
      have := congrArg star hR1
      rw [hsmul, hs1, hst] at this
      exact this
    simp only [OMA.S_mo_185823.cayleyTransform]
    rw [hsmul, hsneg, hssub, hsA, hsι, hci, hneg]
    apply OMA.four
    · rw [show (A - -ι i) * -Rm = (-ι i - A) * Rm by noncomm_ring]; exact hR1
    · rw [show -Rm * (A - -ι i) = Rm * (-ι i - A) by noncomm_ring]; exact hR2
    · rw [show (A - ι i) * -star Rm = (ι i - A) * star Rm by noncomm_ring]; exact hS1
    · rw [show -star Rm * (A - ι i) = star Rm * (ι i - A) by noncomm_ring]; exact hS2
    · have hA : ι i * A = A * ι i := hc i A
      simp only [sub_mul, mul_sub, neg_mul, mul_neg, hA]
      abel

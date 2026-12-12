import OMAStatements.S_mo_185823

namespace OMA.P_mo_185823

open OMA.S_mo_185823

section Helpers

private theorem neg_sub' {R : Type} [Ring R] (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add_rev, neg_neg, ← sub_eq_add_neg]

private theorem sub_neg_eq_add' {R : Type} [Ring R] (a b : R) : a - -b = a + b := by
  rw [sub_eq_add_neg, neg_neg]

private theorem sub_sub_cancel' {R : Type} [Ring R] (a b : R) : a - (a - b) = b := by
  rw [sub_eq_add_neg, neg_sub', sub_eq_add_neg, add_comm b (-a), ← add_assoc,
    add_neg_cancel, zero_add]

private theorem sub_eq_zero' {R : Type} [Ring R] {a b : R} : a - b = 0 → a = b := by
  intro h
  have := congrArg (· + b) h
  rwa [sub_add_cancel, zero_add] at this

private theorem res_comm_op {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜)
    (hcentral : ∀ c x, ι c * x = x * ι c)
    {s : F} {A Rs : 𝒜} (hRs : isResolvent ι s A Rs) :
    Rs * A = A * Rs := by
  have hcomm : (ι s - A) * A = A * (ι s - A) := by
    rw [sub_mul, mul_sub, hcentral s A]
  calc Rs * A = Rs * (A * ((ι s - A) * Rs)) := by rw [hRs.1, mul_one]
    _ = Rs * ((A * (ι s - A)) * Rs) := by rw [mul_assoc A (ι s - A) Rs]
    _ = Rs * (((ι s - A) * A) * Rs) := by rw [← hcomm]
    _ = (Rs * (ι s - A)) * (A * Rs) := by simp only [mul_assoc]
    _ = A * Rs := by rw [hRs.2, one_mul]

private theorem res_comm_pow {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜)
    (hcentral : ∀ c x, ι c * x = x * ι c)
    {s : F} {A Rs : 𝒜} (hRs : isResolvent ι s A Rs) :
    ∀ n : ℕ, Rs * A ^ n = A ^ n * Rs
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ', ← mul_assoc, res_comm_op ι hcentral hRs, mul_assoc,
        res_comm_pow ι hcentral hRs n, ← mul_assoc]

private theorem inv_comm_pair {𝒜 : Type} [Ring 𝒜] {a b ia ib : 𝒜}
    (ha1 : a * ia = 1) (ha2 : ia * a = 1)
    (hb1 : b * ib = 1) (hb2 : ib * b = 1)
    (hab : a * b = b * a) :
    ia * ib = ib * ia := by
  have h1 : ib * a = a * ib := by
    calc ib * a = ib * (a * (b * ib)) := by rw [hb1, mul_one]
      _ = ib * ((a * b) * ib) := by rw [mul_assoc]
      _ = ib * ((b * a) * ib) := by rw [hab]
      _ = (ib * b) * (a * ib) := by simp only [mul_assoc]
      _ = a * ib := by rw [hb2, one_mul]
  calc ia * ib = ia * (ib * (a * ia)) := by rw [ha1, mul_one]
    _ = ia * ((ib * a) * ia) := by simp only [mul_assoc]
    _ = ia * ((a * ib) * ia) := by rw [h1]
    _ = ((ia * a) * ib) * ia := by simp only [mul_assoc]
    _ = ib * ia := by rw [ha2, one_mul]

end Helpers

section SevenParts

private theorem part1_first_resolvent {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜)
    (hsub : ∀ a b, ι (a - b) = ι a - ι b)
    (hcentral : ∀ c x, ι c * x = x * ι c)
    (s t : F) (A Rs Rt : 𝒜)
    (hRs : isResolvent ι s A Rs) (hRt : isResolvent ι t A Rt) :
    Rs - Rt = ι (t - s) * (Rs * Rt) ∧ Rs * Rt = Rt * Rs := by
  have hid : Rs - Rt = Rs * ((ι t - A) - (ι s - A)) * Rt := by
    rw [mul_sub, sub_mul, mul_assoc Rs (ι t - A) Rt, hRt.1, mul_one]
    rw [hRs.2, one_mul]
  have hdiff : (ι t - A) - (ι s - A) = ι (t - s) := by
    rw [hsub t s, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg]
    rw [add_assoc (ι t) (-A) (A + -ι s), ← add_assoc (-A) A (-ι s), neg_add_cancel, zero_add]
    rw [← sub_eq_add_neg]
  have h1 : Rs - Rt = ι (t - s) * (Rs * Rt) := by
    rw [hid, hdiff, ← hcentral (t - s) Rs, mul_assoc]
  have hcomm_op : (ι s - A) * (ι t - A) = (ι t - A) * (ι s - A) := by
    rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub]
    rw [hcentral s (ι t), hcentral s A, ← hcentral t A]
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc]
    rw [add_comm (-(A * ι s)) (A * A + -(ι t * A)),
      add_comm (A * A) (-(ι t * A)),
      add_assoc (-(ι t * A)) (A * A) (-(A * ι s))]
  exact ⟨h1, inv_comm_pair hRs.1 hRs.2 hRt.1 hRt.2 hcomm_op⟩

private theorem part2_second_resolvent {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜)
    (s : F) (A B RsA RsB : 𝒜)
    (hA : isResolvent ι s A RsA) (hB : isResolvent ι s B RsB) :
    RsA - RsB = RsA * (A - B) * RsB ∧ RsA - RsB = RsB * (A - B) * RsA := by
  have hAB : (ι s - B) - (ι s - A) = A - B := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg]
    rw [add_comm (ι s) (-B), add_assoc (-B) (ι s) (A + -ι s)]
    rw [add_comm A (-ι s), ← add_assoc (ι s) (-ι s) A, add_neg_cancel, zero_add, add_comm,
      ← sub_eq_add_neg]
  constructor
  · calc RsA - RsB = RsA * ((ι s - B) - (ι s - A)) * RsB := by
          rw [mul_sub, sub_mul, mul_assoc RsA (ι s - B) RsB, hB.1, mul_one,
            hA.2, one_mul]
      _ = RsA * (A - B) * RsB := by rw [hAB]
  · calc RsA - RsB = -(RsB - RsA) := (neg_sub' RsB RsA).symm
      _ = -(RsB * ((ι s - A) - (ι s - B)) * RsA) := by
          rw [mul_sub, sub_mul, mul_assoc RsB (ι s - A) RsA, hA.1, mul_one,
            hB.2, one_mul]
      _ = -(RsB * (B - A) * RsA) := by
          have hBA : (ι s - A) - (ι s - B) = B - A := by
            rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg]
            rw [add_comm (ι s) (-A), add_assoc (-A) (ι s) (B + -ι s)]
            rw [add_comm B (-ι s), ← add_assoc (ι s) (-ι s) B, add_neg_cancel, zero_add, add_comm,
              ← sub_eq_add_neg]
          rw [hBA]
      _ = RsB * (-(B - A)) * RsA := by rw [← neg_mul, mul_neg]
      _ = RsB * (A - B) * RsA := by rw [neg_sub']

private theorem part3_pseudoresolvent {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜)
    (hsub : ∀ a b, ι (a - b) = ι a - ι b)
    (hcentral : ∀ c x, ι c * x = x * ι c)
    (R : F → 𝒜) (s₀ : F) (B : 𝒜)
    (hres : ∀ s t, R s - R t = ι (t - s) * (R s * R t))
    (hcomm : ∀ s, R s₀ * R s = R s * R s₀)
    (hB1 : R s₀ * B = 1) (hB2 : B * R s₀ = 1) :
    ∀ s, isResolvent ι s (ι s₀ - B) (R s) := by
  intro s
  have hid : ι s - (ι s₀ - B) = ι (s - s₀) + B := by
    rw [hsub s s₀, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg]
    rw [add_comm B (-ι s₀), ← add_assoc]
  have h1 : ι (s - s₀) * R s = 1 - B * R s := by
    have h0 := hres s₀ s
    rw [← mul_assoc, hcentral (s - s₀) (R s₀), mul_assoc] at h0
    have hmul := congrArg (B * ·) h0
    rw [mul_sub, hB2, ← mul_assoc, hB2, one_mul] at hmul
    exact hmul.symm
  have h2 : ι (s - s₀) * R s = 1 - R s * B := by
    have h0 := hres s₀ s
    rw [hcomm s, ← mul_assoc] at h0
    have hmul := congrArg (· * B) h0
    rw [sub_mul, hB1, mul_assoc, hB1, mul_one] at hmul
    exact hmul.symm
  constructor
  · rw [hid, add_mul, h1, sub_add_cancel]
  · rw [hid, mul_add, ← hcentral (s - s₀) (R s), h2, sub_add_cancel]

private theorem part4_ker_im {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜) (R : F → 𝒜)
    (hcentral : ∀ c x, ι c * x = x * ι c)
    (hres : ∀ s t, R s - R t = ι (t - s) * (R s * R t))
    (hcomm : ∀ s t, R s * R t = R t * R s) :
    (∀ s t : F, ∀ x : 𝒜, R s * x = 0 ↔ R t * x = 0) ∧
    (∀ s t : F, ∀ y : 𝒜, (∃ x : 𝒜, R s * x = y) ↔ (∃ x : 𝒜, R t * x = y)) := by
  have hker_imp : ∀ s t x, R s * x = 0 → R t * x = 0 := by
    intro s t x hx
    have h0 := congrArg (· * x) (hres s t)
    rw [sub_mul, hx, zero_sub, mul_assoc, hcomm s t, mul_assoc (R t) (R s) x,
      hx, mul_zero, mul_zero] at h0
    have h1 := congrArg (-·) h0
    rwa [neg_neg, neg_zero] at h1
  have him_imp : ∀ s t y, (∃ x, R s * x = y) → (∃ x, R t * x = y) := by
    rintro s t y ⟨x, rfl⟩
    have h0 := congrArg (· * x) (hres t s)
    rw [sub_mul, mul_assoc, mul_assoc] at h0
    refine ⟨x - ι (s - t) * (R s * x), ?_⟩
    rw [mul_sub, ← mul_assoc (R t) (ι (s - t)) (R s * x), ← hcentral (s - t) (R t),
      mul_assoc (ι (s - t)) (R t) (R s * x), ← h0, sub_sub_cancel']
  exact ⟨fun s t x => ⟨hker_imp s t x, hker_imp t s x⟩,
    fun s t y => ⟨him_imp s t y, him_imp t s y⟩⟩

private theorem part5_spectral_equivariance {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜)
    (hi1 : ι 1 = 1)
    (hsub : ∀ a b, ι (a - b) = ι a - ι b)
    (hmul : ∀ a b, ι (a * b) = ι a * ι b)
    (hcentral : ∀ c x, ι c * x = x * ι c)
    (s lam mu : F) (A Rs v g : 𝒜)
    (hRs : isResolvent ι s A Rs) :
    (A * v = ι lam * v → s ≠ lam → Rs * v = ι (s - lam)⁻¹ * v) ∧
    (Rs * v = ι mu * v → mu ≠ 0 → A * v = ι (s - mu⁻¹) * v) ∧
    (g * A = A * g → (∀ c, g * ι c = ι c * g) → g * Rs = Rs * g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hav hsl
    have hne : s - lam ≠ 0 := fun h => hsl (sub_eq_zero' h)
    have hv : (ι s - A) * v = ι (s - lam) * v := by
      rw [sub_mul, hav, ← sub_mul, hsub]
    have hmul_rs := congrArg (Rs * ·) hv
    rw [← mul_assoc, hRs.2, one_mul, ← mul_assoc, ← hcentral (s - lam) Rs, mul_assoc] at hmul_rs
    have hmul_inv := congrArg (ι (s - lam)⁻¹ * ·) hmul_rs
    rw [← mul_assoc, ← hmul, mul_comm (s - lam)⁻¹ (s - lam),
      DivisionRing.mul_inv_cancel (s - lam) hne, hi1, one_mul] at hmul_inv
    exact hmul_inv.symm
  · intro hrv hmu
    have hv : v = ι mu * ((ι s - A) * v) := by
      have h0 := congrArg ((ι s - A) * ·) hrv
      rw [← mul_assoc, hRs.1, one_mul] at h0
      rw [← mul_assoc (ι s - A) (ι mu) v, ← hcentral mu (ι s - A), mul_assoc] at h0
      exact h0
    have hmul_inv := congrArg (ι mu⁻¹ * ·) hv
    rw [← mul_assoc, ← hmul, mul_comm mu⁻¹ mu,
      DivisionRing.mul_inv_cancel mu hmu, hi1, one_mul] at hmul_inv
    have hsub_eq : ι s * v - A * v = ι mu⁻¹ * v := by
      rw [← sub_mul]
      exact hmul_inv.symm
    have hAv : A * v = ι s * v - ι mu⁻¹ * v := by
      have := congrArg (ι s * v - ·) hsub_eq
      rw [sub_sub_cancel'] at this
      exact this
    rw [hAv, ← sub_mul, ← hsub]
  · intro hgA hgi
    have hg_res : g * (ι s - A) = (ι s - A) * g := by
      rw [mul_sub, sub_mul, hgi s, hgA]
    calc g * Rs = Rs * ((ι s - A) * (g * Rs)) := by rw [← mul_assoc, hRs.2, one_mul]
      _ = Rs * (((ι s - A) * g) * Rs) := by rw [mul_assoc]
      _ = Rs * ((g * (ι s - A)) * Rs) := by rw [← hg_res]
      _ = Rs * (g * ((ι s - A) * Rs)) := by rw [mul_assoc]
      _ = Rs * g := by rw [hRs.1, mul_one]

private theorem part6_neumann {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜)
    (hi1 : ι 1 = 1)
    (hmul : ∀ a b, ι (a * b) = ι a * ι b)
    (hcentral : ∀ c x, ι c * x = x * ι c)
    (s : F) (A Rs : 𝒜) (n : ℕ)
    (hs0 : s ≠ 0) (hRs : isResolvent ι s A Rs) :
    (ι s - A) * neumannSum ι s A n = 1 - ι (s⁻¹ ^ n) * A ^ n ∧
    Rs = neumannSum ι s A n + ι (s⁻¹ ^ n) * (A ^ n * Rs) := by
  have hleft : ∀ k : ℕ, (ι s - A) * neumannSum ι s A k = 1 - ι (s⁻¹ ^ k) * A ^ k := by
    intro k
    induction k with
    | zero =>
        simp [neumannSum, hi1]
    | succ m ih =>
        dsimp only [neumannSum]
        rw [mul_add, ih]
        have hterm1 : ι s * (ι (s⁻¹ ^ (m + 1)) * A ^ m) = ι (s⁻¹ ^ m) * A ^ m := by
          rw [← mul_assoc, ← hmul, pow_succ', ← mul_assoc,
            DivisionRing.mul_inv_cancel s hs0, one_mul]
        have hterm2 : A * (ι (s⁻¹ ^ (m + 1)) * A ^ m) = ι (s⁻¹ ^ (m + 1)) * A ^ (m + 1) := by
          rw [← mul_assoc, ← hcentral (s⁻¹ ^ (m + 1)) A, mul_assoc, ← pow_succ']
        rw [sub_mul, hterm1, hterm2]
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc]
        rw [← add_assoc (-(ι (s⁻¹ ^ m) * A ^ m)) (ι (s⁻¹ ^ m) * A ^ m),
          neg_add_cancel, zero_add]
  refine ⟨hleft n, ?_⟩
  have h1 : Rs * ((ι s - A) * neumannSum ι s A n + ι (s⁻¹ ^ n) * A ^ n) = Rs := by
    rw [hleft n, sub_add_cancel, mul_one]
  rw [mul_add, ← mul_assoc Rs (ι s - A), hRs.2, one_mul] at h1
  rw [← mul_assoc Rs (ι (s⁻¹ ^ n)) (A ^ n), ← hcentral (s⁻¹ ^ n) Rs, mul_assoc] at h1
  rw [res_comm_pow ι hcentral hRs n] at h1
  exact h1.symm

private theorem part7_cayley {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜)
    (conj : F → F) (star : 𝒜 → 𝒜)
    (hi_neg : ∀ a, ι (-a) = -ι a)
    (hcentral : ∀ c x, ι c * x = x * ι c)
    (hstar1 : star 1 = 1)
    (hstar_mul : ∀ x y, star (x * y) = star y * star x)
    (hstar_sub : ∀ x y, star (x - y) = star x - star y)
    (hstar_neg : ∀ x, star (-x) = -star x)
    (hstar_i : ∀ c, star (ι c) = ι (conj c))
    (i : F) (A Rm : 𝒜)
    (hconj_i : conj i = -i) (hstar_A : star A = A)
    (hRm : isResolvent ι (-i) A Rm) :
    cayleyTransform ι i A Rm * star (cayleyTransform ι i A Rm) = 1 ∧
    star (cayleyTransform ι i A Rm) * cayleyTransform ι i A Rm = 1 := by
  have hAp_inv1 : (A + ι i) * (-Rm) = 1 := by
    have h0 : A + ι i = -(-ι i - A) := by
      rw [neg_sub', sub_eq_add_neg, neg_neg, add_comm]
    rw [h0, neg_mul_neg, ← hi_neg i]
    exact hRm.1
  have hAp_inv2 : (-Rm) * (A + ι i) = 1 := by
    have h0 : A + ι i = -(-ι i - A) := by
      rw [neg_sub', sub_eq_add_neg, neg_neg, add_comm]
    rw [h0, neg_mul_neg, ← hi_neg i]
    exact hRm.2
  have hstar_Rm1 : (A - ι i) * (-star Rm) = 1 := by
    have h0 : A - ι i = -(star (ι (-i) - A)) := by
      rw [hi_neg i, hstar_sub, hstar_neg, hstar_i, hconj_i, hi_neg i, neg_neg, hstar_A, neg_sub']
    rw [h0, neg_mul_neg, ← hstar_mul Rm (ι (-i) - A), hRm.2, hstar1]
  have hstar_Rm2 : (-star Rm) * (A - ι i) = 1 := by
    have h0 : A - ι i = -(star (ι (-i) - A)) := by
      rw [hi_neg i, hstar_sub, hstar_neg, hstar_i, hconj_i, hi_neg i, neg_neg, hstar_A, neg_sub']
    rw [h0, neg_mul_neg, ← hstar_mul (ι (-i) - A) Rm, hRm.1, hstar1]
  have hcomm_U : (A - ι i) * (-Rm) = (-Rm) * (A - ι i) := by
    have hcomm_op : (A + ι i) * (A - ι i) = (A - ι i) * (A + ι i) := by
      rw [add_mul, mul_sub, mul_sub, sub_mul, mul_add, mul_add, hcentral i A]
      simp only [sub_eq_add_neg, neg_add_rev, add_assoc]
      rw [add_comm (-(A * ι i)) (A * ι i + -(ι i * ι i)),
        add_assoc (A * ι i) (-(ι i * ι i)) (-(A * ι i))]
    calc (A - ι i) * (-Rm) = (-Rm) * ((A + ι i) * ((A - ι i) * (-Rm))) := by
          rw [← mul_assoc, hAp_inv2, one_mul]
      _ = (-Rm) * (((A + ι i) * (A - ι i)) * (-Rm)) := by rw [mul_assoc]
      _ = (-Rm) * (((A - ι i) * (A + ι i)) * (-Rm)) := by rw [hcomm_op]
      _ = (-Rm) * ((A - ι i) * ((A + ι i) * (-Rm))) := by rw [mul_assoc]
      _ = (-Rm) * (A - ι i) := by rw [hAp_inv1, mul_one]
  have hstar_U : star (cayleyTransform ι i A Rm) = (-star Rm) * (A + ι i) := by
    dsimp only [cayleyTransform]
    rw [hstar_mul, hstar_neg, hstar_sub, hstar_A, hstar_i, hconj_i, hi_neg, sub_neg_eq_add']
  constructor
  · rw [hstar_U]
    dsimp only [cayleyTransform]
    rw [hcomm_U, mul_assoc (-Rm) (A - ι i) ((-star Rm) * (A + ι i))]
    rw [← mul_assoc (A - ι i) (-star Rm) (A + ι i), hstar_Rm1, one_mul, hAp_inv2]
  · rw [hstar_U]
    dsimp only [cayleyTransform]
    rw [hcomm_U, mul_assoc (-star Rm) (A + ι i) ((-Rm) * (A - ι i))]
    rw [← mul_assoc (A + ι i) (-Rm) (A - ι i), hAp_inv1, one_mul, hstar_Rm2]

end SevenParts

end OMA.P_mo_185823

theorem OMA.solution : type_of% @OMA.S_mo_185823.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F 𝒜 _ _ ι hsub hcentral s t A Rs Rt hRs hRt
    exact OMA.P_mo_185823.part1_first_resolvent ι hsub hcentral s t A Rs Rt hRs hRt
  · intro F 𝒜 _ _ ι s A B RsA RsB hA hB
    exact OMA.P_mo_185823.part2_second_resolvent ι s A B RsA RsB hA hB
  · intro F 𝒜 _ _ ι hsub hcentral R s₀ B hres hcomm hB1 hB2
    exact OMA.P_mo_185823.part3_pseudoresolvent ι hsub hcentral R s₀ B hres hcomm hB1 hB2
  · intro F 𝒜 _ _ ι R hcentral hres hcomm
    exact OMA.P_mo_185823.part4_ker_im ι R hcentral hres hcomm
  · intro F 𝒜 _ _ ι hi1 hsub hmul hcentral s lam mu A Rs v g hRs
    exact OMA.P_mo_185823.part5_spectral_equivariance ι hi1 hsub hmul hcentral s lam mu A Rs v g hRs
  · intro F 𝒜 _ _ ι hi1 hmul hcentral s A Rs n hs0 hRs
    exact OMA.P_mo_185823.part6_neumann ι hi1 hmul hcentral s A Rs n hs0 hRs
  · intro F 𝒜 _ _ ι conj star hi_neg hcentral hstar1 hstar_mul hstar_sub hstar_neg hstar_i i A Rm hconj_i hstar_A hRm
    exact OMA.P_mo_185823.part7_cayley ι conj star hi_neg hcentral hstar1 hstar_mul hstar_sub hstar_neg hstar_i i A Rm hconj_i hstar_A hRm

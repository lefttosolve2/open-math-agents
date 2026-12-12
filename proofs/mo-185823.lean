-- Upstream: statements/mo-185823.lean (declaration OMA.S_mo_185823.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_185823
import Mathlib

namespace OMA.S_mo_185823

theorem sb_lc {𝒜 : Type} [Ring 𝒜] {X R Y : 𝒜} (h1 : X * R = 1) (h2 : R * X = 1)
    (hc : Commute X Y) : Commute R Y := by
  show R * Y = Y * R
  calc R * Y = R * Y * (X * R) := by rw [h1, mul_one]
    _ = R * (Y * X) * R := by simp only [mul_assoc]
    _ = R * (X * Y) * R := by rw [hc.eq]
    _ = Y * R := by rw [← mul_assoc R X Y, h2, one_mul]

theorem sb_main : type_of% @main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F 𝒜 _ _ ι hsub hc s t A Rs Rt hs ht
    obtain ⟨hs1, hs2⟩ := hs
    obtain ⟨ht1, ht2⟩ := ht
    have cX : Commute (ι s - A) (ι t - A) :=
      Commute.sub_left (hc s _) (Commute.sub_right (hc t A).symm (Commute.refl A))
    refine ⟨?_, ?_⟩
    · calc Rs - Rt = Rs * ((ι t - A) * Rt) - (Rs * (ι s - A)) * Rt := by
            rw [ht1, hs2, mul_one, one_mul]
        _ = Rs * (ι t - ι s) * Rt := by noncomm_ring
        _ = ι (t - s) * (Rs * Rt) := by rw [← hsub, ← hc (t - s) Rs, mul_assoc]
    · exact (sb_lc ht1 ht2 (sb_lc hs1 hs2 cX).symm).symm
  · intro F 𝒜 _ _ ι s A B RsA RsB hA hB
    obtain ⟨a1, a2⟩ := hA
    obtain ⟨b1, b2⟩ := hB
    constructor
    · calc RsA - RsB = RsA * ((ι s - B) * RsB) - (RsA * (ι s - A)) * RsB := by
            rw [b1, a2, mul_one, one_mul]
        _ = RsA * (A - B) * RsB := by noncomm_ring
    · calc RsA - RsB = (RsB * (ι s - B)) * RsA - RsB * ((ι s - A) * RsA) := by
            rw [b2, a1, mul_one, one_mul]
        _ = RsB * (A - B) * RsA := by noncomm_ring
  · intro F 𝒜 _ _ ι hsub hc R s₀ B hres hcomm h1 h2 s
    have e : ι s - (ι s₀ - B) = ι (s - s₀) + B := by rw [hsub]; abel
    have k := hres s₀ s
    show (ι s - (ι s₀ - B)) * R s = 1 ∧ R s * (ι s - (ι s₀ - B)) = 1
    rw [e]
    constructor
    · have k1 : 1 - B * R s = ι (s - s₀) * R s := by
        calc 1 - B * R s = B * (R s₀ - R s) := by rw [mul_sub, h2]
          _ = B * (ι (s - s₀) * (R s₀ * R s)) := by rw [k]
          _ = ι (s - s₀) * R s := by
            rw [← mul_assoc, ← hc, mul_assoc, ← mul_assoc B, h2, one_mul]
      rw [add_mul, ← k1]; abel
    · have k1 : 1 - R s * B = ι (s - s₀) * R s := by
        calc 1 - R s * B = (R s₀ - R s) * B := by rw [sub_mul, h1]
          _ = ι (s - s₀) * (R s * R s₀) * B := by rw [k, hcomm]
          _ = ι (s - s₀) * R s := by rw [mul_assoc, mul_assoc, h1, mul_one]
      rw [mul_add, ← hc, ← k1]; abel
  · intro F 𝒜 _ _ ι R hc hres hcomm
    have ker : ∀ s t : F, ∀ x : 𝒜, R s * x = 0 → R t * x = 0 := by
      intro s t x h
      calc R t * x = R s * x - (R s - R t) * x := by noncomm_ring
        _ = R s * x - ι (t - s) * (R t * (R s * x)) := by rw [hres s t, hcomm s t]; noncomm_ring
        _ = 0 := by rw [h]; simp
    have img : ∀ s t : F, ∀ x : 𝒜, ∃ x' : 𝒜, R t * x' = R s * x := by
      intro s t x
      refine ⟨x + ι (t - s) * (R s * x), ?_⟩
      calc R t * (x + ι (t - s) * (R s * x)) = R t * x + ι (t - s) * (R t * R s) * x := by
            rw [mul_add, ← mul_assoc (R t), ← hc]; noncomm_ring
        _ = R s * x := by rw [← hcomm s t, ← hres s t]; noncomm_ring
    refine ⟨fun s t x => ⟨ker s t x, ker t s x⟩, fun s t y => ⟨?_, ?_⟩⟩
    · rintro ⟨x, rfl⟩
      exact img s t x
    · rintro ⟨x, rfl⟩
      exact img t s x
  · intro F 𝒜 _ _ ι h1 hsub hmul hc s lam mu A Rs v g hr
    obtain ⟨r1, r2⟩ := hr
    refine ⟨?_, ?_, ?_⟩
    · intro hv hne
      have e : (ι s - A) * v = ι (s - lam) * v := by rw [sub_mul, hv, hsub, sub_mul]
      have hne' : s - lam ≠ 0 := sub_ne_zero.mpr hne
      calc Rs * v = ι ((s - lam)⁻¹ * (s - lam)) * (Rs * v) := by
            rw [inv_mul_cancel₀ hne', h1, one_mul]
        _ = ι (s - lam)⁻¹ * (Rs * (ι (s - lam) * v)) := by
            rw [hmul, ← mul_assoc Rs, ← hc (s - lam) Rs]; simp only [mul_assoc]
        _ = ι (s - lam)⁻¹ * v := by rw [← e, ← mul_assoc Rs, r2, one_mul]
    · intro hv hmu
      have e1 : v = ι mu * ((ι s - A) * v) := by
        calc v = (ι s - A) * (Rs * v) := by rw [← mul_assoc, r1, one_mul]
          _ = ι mu * ((ι s - A) * v) := by rw [hv, ← mul_assoc, ← hc mu, mul_assoc]
      have e2 : (ι s - A) * v = ι mu⁻¹ * v := by
        calc (ι s - A) * v = ι (mu⁻¹ * mu) * ((ι s - A) * v) := by
              rw [inv_mul_cancel₀ hmu, h1, one_mul]
          _ = ι mu⁻¹ * (ι mu * ((ι s - A) * v)) := by rw [hmul, mul_assoc]
          _ = ι mu⁻¹ * v := by rw [← e1]
      calc A * v = ι s * v - (ι s - A) * v := by noncomm_ring
        _ = ι (s - mu⁻¹) * v := by rw [e2, hsub, sub_mul]
    · intro hg hgc
      have cg : Commute g (ι s - A) := Commute.sub_right (hgc s) hg
      exact (sb_lc r1 r2 cg.symm).symm
  · intro F 𝒜 _ _ ι h1 hmul hc s A Rs n hs hr
    obtain ⟨r1, r2⟩ := hr
    have key : ∀ n, (ι s - A) * neumannSum ι s A n = 1 - ι (s⁻¹ ^ n) * A ^ n := by
      intro n
      induction n with
      | zero => simp [neumannSum, h1]
      | succ n ih =>
        have e : ι s * ι (s⁻¹ ^ (n + 1)) = ι (s⁻¹ ^ n) := by
          rw [← hmul, show s * s⁻¹ ^ (n + 1) = s⁻¹ ^ n by
            rw [pow_succ, mul_comm, mul_assoc, inv_mul_cancel₀ hs, mul_one]]
        have e2 : A * (ι (s⁻¹ ^ (n + 1)) * A ^ n) = ι (s⁻¹ ^ (n + 1)) * A ^ (n + 1) := by
          rw [← mul_assoc, ← hc, mul_assoc, ← pow_succ']
        rw [neumannSum, mul_add, ih, sub_mul, e2, ← mul_assoc, e]
        abel
    refine ⟨key n, ?_⟩
    have cA : Commute Rs A := sb_lc r1 r2 (Commute.sub_left (hc s A) (Commute.refl A))
    calc Rs = Rs * ((ι s - A) * neumannSum ι s A n) + Rs * (ι (s⁻¹ ^ n) * A ^ n) := by
          rw [key, mul_sub, mul_one, sub_add_cancel]
      _ = neumannSum ι s A n + ι (s⁻¹ ^ n) * (A ^ n * Rs) := by
          rw [← mul_assoc Rs (ι s - A), r2, one_mul, ← mul_assoc Rs (ι _), ← hc, mul_assoc,
            (cA.pow_right n).eq]
  · intro F 𝒜 _ _ ι conj star hneg hc s1 smul ssub sneg sι i A Rm hci hA hr
    obtain ⟨m1, m2⟩ := hr
    rw [hneg] at m1 m2
    have sR1 : (ι i - A) * star Rm = 1 := by
      have := congrArg star m2
      rwa [smul, ssub, sneg, sι, hci, hneg, neg_neg, hA, s1] at this
    have sR2 : star Rm * (ι i - A) = 1 := by
      have := congrArg star m1
      rwa [smul, ssub, sneg, sι, hci, hneg, neg_neg, hA, s1] at this
    have hst : star (cayleyTransform ι i A Rm) = -star Rm * (A + ι i) := by
      unfold cayleyTransform
      rw [smul, sneg, ssub, hA, sι, hci, hneg, sub_neg_eq_add]
    rw [hst]
    unfold cayleyTransform
    have cR : Commute Rm (A - ι i) :=
      sb_lc m1 m2 (Commute.sub_left (Commute.neg_left (hc i (A - ι i))) ((Commute.refl A).sub_right (hc i A).symm))
    have e1 : (A - ι i) * star Rm = -1 := by rw [← sR1]; noncomm_ring
    have e2 : Rm * (A + ι i) = -1 := by rw [← m2]; noncomm_ring
    have e3 : star Rm * (A - ι i) = -1 := by rw [← sR2]; noncomm_ring
    have e4 : (A + ι i) * Rm = -1 := by rw [← m1]; noncomm_ring
    have cAA : Commute (A + ι i) (A - ι i) :=
      Commute.add_left ((Commute.refl A).sub_right (hc i A).symm) (hc i _)
    constructor
    · calc (A - ι i) * -Rm * (-star Rm * (A + ι i)) = (A - ι i) * Rm * star Rm * (A + ι i) := by
            noncomm_ring
        _ = Rm * ((A - ι i) * star Rm) * (A + ι i) := by rw [← cR.eq]; noncomm_ring
        _ = 1 := by rw [e1, mul_neg_one, neg_mul, e2, neg_neg]
    · calc -star Rm * (A + ι i) * ((A - ι i) * -Rm) = star Rm * ((A + ι i) * (A - ι i)) * Rm := by
            noncomm_ring
        _ = star Rm * (A - ι i) * ((A + ι i) * Rm) := by rw [cAA.eq]; noncomm_ring
        _ = 1 := by rw [e3, e4]; noncomm_ring

end OMA.S_mo_185823

theorem OMA.solution : type_of% @OMA.S_mo_185823.main := OMA.S_mo_185823.sb_main

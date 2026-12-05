import OMAStatements.S_mo_403540
open OMA.S_mo_403540
namespace OMAAux_S_mo_403540

theorem main_aux : ∀ (A : Type*) [CStarAlgebra A] (p q : A),
    IsStarProjection p → IsStarProjection q →
    ((∃ u ∈ unitary A, u * p * star u = q) ↔
      ((∃ v : A, star v * v = p ∧ v * star v = q) ∧
        (∃ w : A, star w * w = 1 - p ∧ w * star w = 1 - q)))  := by
  intro A _ p q hp hq
  have hpp : p * p = p := hp.isIdempotentElem
  have hqq : q * q = q := hq.isIdempotentElem
  have hps : star p = p := hp.isSelfAdjoint
  have hqs : star q = q := hq.isSelfAdjoint
  have partialIso : ∀ (v e f : A), e * e = e → star e = e → f * f = f → star f = f →
      star v * v = e → v * star v = f → v * e = v ∧ f * v = v := by
    intro v e f he hes hf hfs h1 h2
    constructor
    · refine sub_eq_zero.1 ((CStarRing.star_mul_self_eq_zero_iff _).1 ?_)
      have a1 : star (v * e - v) * (v * e - v)
          = e * (star v * v) * e - e * (star v * v) - (star v * v) * e + star v * v := by
        rw [star_sub, star_mul, hes]
        noncomm_ring
      rw [a1, h1]
      simp only [he]
      abel
    · refine sub_eq_zero.1 ((CStarRing.star_mul_self_eq_zero_iff _).1 ?_)
      have a1 : star (f * v - v) * (f * v - v)
          = star v * (f * f) * v - star v * f * v - star v * f * v + star v * v := by
        rw [star_sub, star_mul, hfs]
        noncomm_ring
      have a2 : star v * f * v = e := by
        rw [← h2]
        calc star v * (v * star v) * v = (star v * v) * (star v * v) := by noncomm_ring
          _ = e := by rw [h1, he]
      rw [a1, hf, a2, h1]
      abel
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h1 : star u * u = 1 := (Unitary.mem_iff.1 hu).1
    have h2 : u * star u = 1 := (Unitary.mem_iff.1 hu).2
    have key : ∀ e : A, e * e = e → star e = e →
        star (u * e) * (u * e) = e ∧ (u * e) * star (u * e) = u * e * star u := by
      intro e he hes
      constructor
      · rw [star_mul, hes]
        calc e * star u * (u * e) = e * (star u * u) * e := by noncomm_ring
          _ = e := by rw [h1, mul_one, he]
      · rw [star_mul, hes]
        calc u * e * (e * star u) = u * (e * e) * star u := by noncomm_ring
          _ = u * e * star u := by rw [he]
    have h1p : (1 - p) * (1 - p) = 1 - p := by
      rw [mul_sub, sub_mul, sub_mul, hpp]
      simp
    have h1ps : star (1 - p) = 1 - p := by rw [star_sub, star_one, hps]
    refine ⟨⟨u * p, (key p hpp hps).1, (key p hpp hps).2⟩,
      ⟨u * (1 - p), (key _ h1p h1ps).1, ?_⟩⟩
    rw [(key _ h1p h1ps).2, mul_sub, sub_mul, mul_one, h2]
  · rintro ⟨⟨v, hv1, hv2⟩, w, hw1, hw2⟩
    have h1p : (1 - p) * (1 - p) = 1 - p := by
      rw [mul_sub, sub_mul, sub_mul, hpp]
      simp
    have h1ps : star (1 - p) = 1 - p := by rw [star_sub, star_one, hps]
    have h1q : (1 - q) * (1 - q) = 1 - q := by
      rw [mul_sub, sub_mul, sub_mul, hqq]
      simp
    have h1qs : star (1 - q) = 1 - q := by rw [star_sub, star_one, hqs]
    obtain ⟨vp, qv⟩ := partialIso v p q hpp hps hqq hqs hv1 hv2
    obtain ⟨wp, qw⟩ := partialIso w (1 - p) (1 - q) h1p h1ps h1q h1qs hw1 hw2
    have q0 : q * (1 - q) = 0 := by rw [mul_sub, mul_one, hqq, sub_self]
    have q1 : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hqq, sub_self]
    have p0 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hpp, sub_self]
    have p1 : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hpp, sub_self]
    have sv : star v * q = star v := by
      have := congrArg star qv
      rwa [star_mul, hqs] at this
    have sw : star w * (1 - q) = star w := by
      have := congrArg star qw
      rwa [star_mul, h1qs] at this
    have psv : p * star v = star v := by
      have := congrArg star vp
      rwa [star_mul, hps] at this
    have psw : (1 - p) * star w = star w := by
      have := congrArg star wp
      rwa [star_mul, h1ps] at this
    have vw : star v * w = 0 := by
      calc star v * w = (star v * q) * ((1 - q) * w) := by rw [sv, qw]
        _ = star v * (q * (1 - q)) * w := by noncomm_ring
        _ = 0 := by rw [q0, mul_zero, zero_mul]
    have wv : star w * v = 0 := by
      calc star w * v = (star w * (1 - q)) * (q * v) := by rw [sw, qv]
        _ = star w * ((1 - q) * q) * v := by noncomm_ring
        _ = 0 := by rw [q1, mul_zero, zero_mul]
    have vws : v * star w = 0 := by
      calc v * star w = (v * p) * ((1 - p) * star w) := by rw [vp, psw]
        _ = v * (p * (1 - p)) * star w := by noncomm_ring
        _ = 0 := by rw [p0, mul_zero, zero_mul]
    have wvs : w * star v = 0 := by
      calc w * star v = (w * (1 - p)) * (p * star v) := by rw [wp, psv]
        _ = w * ((1 - p) * p) * star v := by noncomm_ring
        _ = 0 := by rw [p1, mul_zero, zero_mul]
    have wp0 : w * p = 0 := by
      calc w * p = (w * (1 - p)) * p := by rw [wp]
        _ = w * ((1 - p) * p) := by rw [mul_assoc]
        _ = 0 := by rw [p1, mul_zero]
    have u1 : star (v + w) * (v + w) = 1 := by
      rw [star_add, add_mul, mul_add, mul_add, hv1, hw1, vw, wv]
      abel
    have u2 : (v + w) * star (v + w) = 1 := by
      rw [star_add, add_mul, mul_add, mul_add, hv2, hw2, vws, wvs]
      abel
    refine ⟨v + w, Unitary.mem_iff.2 ⟨u1, u2⟩, ?_⟩
    rw [add_mul v w p, vp, wp0, add_zero, star_add, mul_add, hv2, vws, add_zero]
end OMAAux_S_mo_403540

theorem OMA.solution : type_of% @OMA.S_mo_403540.main := by exact @OMAAux_S_mo_403540.main_aux

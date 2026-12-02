import OMAStatements.S_mo_210781
import Mathlib
namespace OMA.S_mo_210781

lemma key (R ε x y a b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < a^2+b^2) (hP : x^2+y^2 ≤ R^2)
    (h : (x*b-y*a)^2 ≤ ε^2*(a^2+b^2)) :
    ∃ t : ℝ, 0 ≤ t ∧ (t*a)^2 + (t*b)^2 ≤ R^2 ∧
      (x - t*a)^2 + (y - t*b)^2 ≤ ε^2 := by
  refine ⟨(x*a+y*b)/(a^2+b^2), by positivity, ?_, ?_⟩
  · have : ((x*a+y*b)/(a^2+b^2)*a)^2 + ((x*a+y*b)/(a^2+b^2)*b)^2 = (x*a+y*b)^2/(a^2+b^2) := by
      field_simp <;> ring
    rw [this, div_le_iff₀ hs]
    nlinarith [sq_nonneg (x*b-y*a), mul_le_mul_of_nonneg_right hP hs.le]
  · have : (x - (x*a+y*b)/(a^2+b^2)*a)^2 + (y - (x*a+y*b)/(a^2+b^2)*b)^2 = (x*b-y*a)^2/(a^2+b^2) := by
      field_simp <;> ring
    rw [this, div_le_iff₀ hs]
    linarith

lemma sufficiency (R ε : ℝ) (h1 : 1 ≤ R) (h2 : if R^2 < 2 then 1 ≤ 2*ε^2 else 1 ≤ 5*ε^2) :
    Blocked R ε := by
  intro a b ha hb hab
  have hs : 0 < a^2+b^2 := by
    rcases ha.lt_or_eq with h | h
    · positivity
    · subst h; have : 0 < b := by linarith
      positivity
  have hR1 : 1 ≤ R^2 := by nlinarith
  split_ifs at h2 with hR
  · by_cases hba : b ≤ a
    · obtain ⟨t, h0, h3, h4⟩ := key R ε 1 0 a b (by norm_num) le_rfl ha hb hs (by push_cast; nlinarith)
        (by nlinarith [mul_le_mul_of_nonneg_right h2 hs.le])
      exact ⟨3, 2, Nat.prime_three, Nat.prime_two, Or.inl (by norm_num), by push_cast; nlinarith,
        t, h0, h3, by norm_num at h4 ⊢ <;> linarith⟩
    · push_neg at hba
      obtain ⟨t, h0, h3, h4⟩ := key R ε 0 1 a b le_rfl (by norm_num) ha hb hs (by push_cast; nlinarith)
        (by nlinarith [mul_le_mul_of_nonneg_right h2 hs.le])
      exact ⟨2, 3, Nat.prime_two, Nat.prime_three, Or.inr (by norm_num), by push_cast; nlinarith,
        t, h0, h3, by norm_num at h4 ⊢ <;> linarith⟩
  · push_neg at hR
    have e := mul_le_mul_of_nonneg_right h2 hs.le
    by_cases c1 : 4*b^2 ≤ a^2
    · obtain ⟨t, h0, h3, h4⟩ := key R ε 1 0 a b (by norm_num) le_rfl ha hb hs (by push_cast; nlinarith)
        (by nlinarith)
      exact ⟨3, 2, Nat.prime_three, Nat.prime_two, Or.inl (by norm_num), by push_cast; nlinarith,
        t, h0, h3, by norm_num at h4 ⊢ <;> linarith⟩
    by_cases c2 : 4*a^2 ≤ b^2
    · obtain ⟨t, h0, h3, h4⟩ := key R ε 0 1 a b le_rfl (by norm_num) ha hb hs (by push_cast; nlinarith)
        (by nlinarith)
      exact ⟨2, 3, Nat.prime_two, Nat.prime_three, Or.inr (by norm_num), by push_cast; nlinarith,
        t, h0, h3, by norm_num at h4 ⊢ <;> linarith⟩
    push_neg at c1 c2
    obtain ⟨t, h0, h3, h4⟩ := key R ε 1 1 a b (by norm_num) (by norm_num) ha hb hs (by push_cast; nlinarith)
      (by nlinarith [mul_nonneg ha hb])
    exact ⟨3, 3, Nat.prime_three, Nat.prime_three, Or.inl (by norm_num), by push_cast; nlinarith,
      t, h0, h3, by norm_num at h4 ⊢ <;> linarith⟩

lemma necessity (R ε : ℝ) (hR0' : 0 ≤ R) (hB : Blocked R ε) :
    1 ≤ R ∧ (if R^2 < 2 then 1 ≤ 2*ε^2 else 1 ≤ 5*ε^2) := by
  have h1 : 1 ≤ R := by
    by_contra hn
    push_neg at hn
    obtain ⟨p, q, hp, hq, hne, hd, -⟩ := hB 1 0 (by norm_num) le_rfl (by norm_num)
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hR0 : R^2 < 1 := by
      nlinarith
    have : p = 2 ∧ q = 2 := by
      have a1 : (p:ℝ) < 3 := by
        by_contra hc; push_neg at hc; nlinarith [sq_nonneg ((q:ℝ)-2)]
      have a2 : (q:ℝ) < 3 := by
        by_contra hc; push_neg at hc; nlinarith [sq_nonneg ((p:ℝ)-2)]
      have : p < 3 := by exact_mod_cast a1
      have : q < 3 := by exact_mod_cast a2
      omega
    omega
  refine ⟨h1, ?_⟩
  split_ifs with hR
  · by_contra hn
    push_neg at hn
    obtain ⟨p, q, hp, hq, hne, hd, t, ht, -, hdist⟩ := hB 1 1 (by norm_num) (by norm_num) (by norm_num)
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have a1 : p ≤ 3 := by
      by_contra hc; push_neg at hc
      have : (4:ℝ) ≤ p := by exact_mod_cast hc
      nlinarith [sq_nonneg ((q:ℝ)-2)]
    have a2 : q ≤ 3 := by
      by_contra hc; push_neg at hc
      have : (4:ℝ) ≤ q := by exact_mod_cast hc
      nlinarith [sq_nonneg ((p:ℝ)-2)]
    interval_cases p <;> interval_cases q <;> (try simp at hne) <;> norm_num at hd hdist <;> nlinarith [sq_nonneg (2*t-1)]
  · by_contra hn
    push_neg at hn
    obtain ⟨p, q, hp, hq, hne, hd, t, ht, -, hdist⟩ := hB 2 1 (by norm_num) (by norm_num) (by norm_num)
    have hz : (p:ℤ) - 2*(q:ℤ) + 2 ≠ 0 := by
      intro h
      have h' : p + 2 = 2*q := by omega
      have := hp.eq_one_or_self_of_dvd 2 ⟨q-1, by omega⟩
      have hp2 : p = 2 := by omega
      have hq2 : q = 2 := by omega
      rcases hne with h | h <;> contradiction
    have hz1 : (1:ℤ) ≤ ((p:ℤ) - 2*(q:ℤ) + 2)^2 := by
      have := Int.one_le_abs hz
      nlinarith [abs_mul_abs_self ((p:ℤ) - 2*(q:ℤ) + 2)]
    have hz2 : (1:ℝ) ≤ ((p:ℝ) - 2*(q:ℝ) + 2)^2 := by exact_mod_cast hz1
    nlinarith [sq_nonneg (2*((p:ℝ)-2-t*2)+((q:ℝ)-2-t*1))]

end OMA.S_mo_210781

theorem OMA.solution : type_of% @OMA.S_mo_210781.main :=
  fun R ε hR _ => ⟨OMA.S_mo_210781.necessity R ε hR, fun h => OMA.S_mo_210781.sufficiency R ε h.1 h.2⟩

import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H2_R1

-- Credit: @NathanNT
open Finset
namespace SphereChart
private abbrev V3 := Fin 3 → ℝ

private lemma coords {p q : V3} (a : p 0 = q 0) (b : p 1 = q 1) (c : p 2 = q 2) : p = q := by
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c

private noncomputable def X (u : V3) (i : Fin 3) := u i / (1 - u 2)

private lemma norm_x (u : V3) (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) :
    (X u 0 ^ 2 + X u 1 ^ 2 + 1) * (1 - u 2) = 2 := by
  have hn := sub_ne_zero.mpr hu.2.ne'
  unfold X
  field_simp
  nlinarith [hu.1]

private lemma stereo {u v : V3} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1)
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 ∧ v 2 < 1)
    (ha : X u 0 = X v 0) (hb : X u 1 = X v 1) : u = v := by
  have h := norm_x u hu
  rw [ha,hb] at h
  have he := mul_left_cancel₀ (show X v 0 ^ 2 + X v 1 ^ 2 + 1 ≠ 0 by positivity)
    (h.trans (norm_x v hv).symm)
  have hc : u 2 = v 2 := sub_right_inj.mp he
  unfold X at ha hb
  rw [hc] at ha hb
  have hn := sub_ne_zero.mpr hv.2.ne'
  exact coords ((div_left_inj' hn).mp ha) ((div_left_inj' hn).mp hb) hc

private lemma nondeg {a b d e : ℝ} (hd : a*a + b*b ≠ 0) (he : d ≠ 0 ∨ e ≠ 0) :
    d*a - e*b ≠ 0 ∨ d*b + e*a ≠ 0 := by
  by_contra! h
  rcases he with h' | h'
  · apply mul_ne_zero h' hd
    linear_combination a * h.1 + b * h.2
  apply mul_ne_zero h' hd
  linear_combination a * h.2 - b * h.1

-- The sign of the normal is fixed by its first nonzero coordinate.
private lemma normalize (a b c : ℝ) (hne : a ≠ 0 ∨ b ≠ 0) :
    ∃ n : V3, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
    ∀ x y z : ℝ, a*x + b*y + c*z = 0 ↔ n 0*x + n 1*y + n 2*z = 0 := by
  let r := Real.sqrt (a^2 + b^2)
  have hr : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hp : 0 < r := Real.sqrt_pos.mpr (by rcases hne with h | h <;> positivity)
  have ex : ∃ s : ℝ, s ≠ 0 ∧ s ^ 2 = a ^ 2 + b ^ 2 ∧
      (0 < a/s ∨ (a/s = 0 ∧ 0 < b/s)) := by
    rcases lt_trichotomy a 0 with ha | ha | ha
    · exact ⟨-r,neg_ne_zero.mpr hp.ne',by rw [neg_sq,hr],
        Or.inl (div_pos_of_neg_of_neg ha (neg_neg_of_pos hp))⟩
    · have hb := hne.resolve_left (not_not.mpr ha)
      rcases hb.lt_or_gt with hb | hb
      · exact ⟨-r,neg_ne_zero.mpr hp.ne',by rw [neg_sq,hr],
          Or.inr ⟨by rw [ha,zero_div],div_pos_of_neg_of_neg hb (neg_neg_of_pos hp)⟩⟩
      exact ⟨r,hp.ne',hr,Or.inr ⟨by rw [ha,zero_div],div_pos hb hp⟩⟩
    exact ⟨r,hp.ne',hr,Or.inl (div_pos ha hp)⟩
  obtain ⟨s,hs,hs',sgn⟩ := ex
  refine ⟨![a/s,b/s,c/s],⟨?_,sgn⟩,?_⟩
  · change (a/s)^2 + (b/s)^2 = 1
    field_simp
    linarith
  intro x y z
  change _ ↔ a/s*x + b/s*y + c/s*z = 0
  field_simp
  rw [zero_mul]

end SphereChart
open SphereChart

set_option maxHeartbeats 2600000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H2_R1.H2
  classical
  intro U C canon B sphere cap four p hp q hq hpq z g h T f P D
  let L := g q
  let d := z q 0
  let e := z q 1
  have heq : L = d*d + e*e := rfl
  have hn : d*d + e*e ≠ 0 := by
    intro he
    have d0 : d = 0 := by nlinarith [sq_nonneg e]
    have e0 : e = 0 := by nlinarith [sq_nonneg d]
    exact hpq (stereo (sphere p hp) (sphere q hq) (sub_eq_zero.mp d0).symm (sub_eq_zero.mp e0).symm)
  have ne : L ≠ 0 := hn
  have zp : g p = 0 := by simp [g,z]
  have hp0 : h p = 0 := by simp [h,z]
  let A := U \ T
  have nz (u : V3) (hu : u ∈ A) : h u ≠ 0 :=
    fun hh => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,hh⟩)
  have plane (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
      (U.filter fun u => a * g u + b * h u + c = 0).card ≤ 4 := by
    let m := a*d - b*e
    let n := a*e + b*d
    let k := c - (m * X p 0 + n * X p 1)
    obtain ⟨r,hr,he⟩ := normalize m n k (nondeg hn hab)
    refine le_trans (card_le_card ?_) (cap r hr)
    intro u hu
    obtain ⟨hu,hg⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨hu,(he _ _ _).mp ?_⟩
    have hz : m * X u 0 + n * X u 1 + k = 0 := by
      change a * (d * (X u 0 - X p 0) + e * (X u 1 - X p 1)) +
        b * (d * (X u 1 - X p 1) - e * (X u 0 - X p 0)) + c = 0 at hg
      unfold k m n
      linear_combination hg
    have hh := sub_ne_zero.mpr (sphere u hu).2.ne'
    change m * (u 0 / (1 - u 2)) + n * (u 1 / (1 - u 2)) + k = 0 at hz
    field_simp at hz
    linarith
  let r (n : V3) := n 0 * d + n 1 * e
  let s (n : V3) := n 1 * d - n 0 * e
  let w (n : V3) := L * (n 0 * X p 0 + n 1 * X p 1 + n 2)
  have eqB (n u : V3) (hu : u ∈ U) :
      u ∈ B n ↔ r n * g u + s n * h u + w n = 0 := by
    have he : r n * g u + s n * h u + w n = L * (n 0 * X u 0 + n 1 * X u 1 + n 2) := by
      change r n * (d * (X u 0 - X p 0) + e * (X u 1 - X p 1)) +
        s n * (d * (X u 1 - X p 1) - e * (X u 0 - X p 0)) + w n = _
      unfold r s w
      rw [heq]
      ring
    rw [he,mul_eq_zero,or_iff_right ne]
    unfold B
    rw [mem_filter,and_iff_right hu]
    change _ ↔ n 0 * (u 0 / (1 - u 2)) + n 1 * (u 1 / (1 - u 2)) + n 2 = 0
    have hh := sub_ne_zero.mpr (sphere u hu).2.ne'
    field_simp
    constructor <;> intro H <;> linarith
  have scale (n m : V3) (nc : canon n) (mc : canon m) (t : ℝ)
      (hr : r n = t * r m) (hs : s n = t * s m) (hw : w n = t * w m) : n = m := by
    unfold r at hr
    unfold s at hs
    have h₀ : n 0 = t * m 0 := by
      apply mul_left_cancel₀ hn
      linear_combination d * hr - e * hs
    have h₁ : n 1 = t * m 1 := by
      apply mul_left_cancel₀ hn
      linear_combination e * hr + d * hs
    have ht : t = 1 ∨ t = -1 := by
      have hh := nc.1
      rw [h₀,h₁] at hh
      have eq : (t - 1) * (t + 1) = 0 := by linear_combination hh - t ^ 2 * mc.1
      rcases mul_eq_zero.mp eq with hh | hh
      · exact Or.inl (by linarith)
      exact Or.inr (by linarith)
    rcases ht with rfl | rfl
    · simp only [one_mul] at h₀ h₁ hw
      unfold w at hw
      rw [h₀,h₁] at hw
      exact coords h₀ h₁ (add_left_cancel (mul_left_cancel₀ ne hw))
    simp only [neg_one_mul] at h₀ h₁
    rcases nc.2 with hh | ⟨hh,h'⟩ <;> rcases mc.2 with hk | ⟨hk,hk'⟩ <;> linarith
  let l (n : V3) := (1 + L * (r n / w n), L * (s n / w n))
  have outside (n : V3) (hn' : n ∈ D) (u : V3) (hu : u ∈ B n) : u ∈ A :=
    mem_sdiff.mpr ⟨(mem_filter.mp hu).1,fun ht => disjoint_left.mp (mem_filter.mp hn').2 hu ht⟩
  have wn (n : V3) (hn' : n ∈ D) : w n ≠ 0 := by
    intro he
    have hh : p ∈ B n := (eqB _ _ hp).mpr (by rw [zp,hp0,he]; ring)
    exact nz _ (outside n hn' p hh) hp0
  have graph (n : V3) (hn' : n ∈ D) (u : V3) (hu : u ∈ A) :
      u ∈ B n ↔ (f u).2 = (l n).1 * (f u).1 + (l n).2 := by
    rw [eqB _ _ (mem_sdiff.mp hu).1]
    change _ ↔ (g u - L) / h u = (1 + L * (r n / w n)) * (g u / h u) + L * (s n / w n)
    have hw := wn n hn'
    have hh := nz u hu
    field_simp
    constructor
    · intro he
      linear_combination -L * he
    intro he
    apply mul_left_cancel₀ ne
    linear_combination -he
  constructor
  · intro a b
    unfold P
    rw [filter_image]
    by_cases hab : 1 - a ≠ 0 ∨ -b ≠ 0
    · refine card_image_le.trans ((card_le_card ?_).trans (plane (1-a) (-b) (-L) hab))
      intro u hu
      obtain ⟨hu,he⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨(mem_sdiff.mp hu).1,?_⟩
      change (g u - L) / h u = a * (g u / h u) + b at he
      have hh := nz u hu
      field_simp at he
      linarith
    push Not at hab
    have ha : a = 1 := by linarith [hab.1]
    have hb : b = 0 := by linarith [hab.2]
    subst a b
    have hempty : A.filter (fun u => (f u).2 = 1 * (f u).1 + 0) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨hu,he⟩ := mem_filter.mp hu
      rw [one_mul,add_zero] at he
      have he' : g u - L = g u := (div_left_inj' (nz u hu)).mp he
      exact ne (by linarith)
    rw [hempty,image_empty,card_empty]
    decide
  refine ⟨l,?_,?_⟩
  · intro n hn' m hm he
    obtain ⟨hr,hs⟩ := Prod.mk.inj he
    have hh := mul_left_cancel₀ ne (add_left_cancel hr)
    have hk := mul_left_cancel₀ ne hs
    apply scale _ _ (four n (mem_filter.mp hn').1).1 (four m (mem_filter.mp hm).1).1 (w n / w m)
    · rw [div_mul_eq_mul_div,eq_div_iff (wn m hm),mul_comm (w n)]
      exact (div_eq_div_iff (wn n hn') (wn m hm)).mp hh
    · rw [div_mul_eq_mul_div,eq_div_iff (wn m hm),mul_comm (w n)]
      exact (div_eq_div_iff (wn n hn') (wn m hm)).mp hk
    exact (div_mul_cancel₀ _ (wn m hm)).symm
  intro n hn'
  ext p
  constructor
  · intro hp'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp'
    have hA := outside _ hn' _ hu
    exact mem_filter.mpr ⟨mem_image_of_mem f hA,(graph n hn' u hA).mp hu⟩
  intro hp'
  obtain ⟨hp',hl⟩ := mem_filter.mp hp'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp'
  exact mem_image.mpr ⟨u,(graph n hn' u hu).mpr hl,rfl⟩

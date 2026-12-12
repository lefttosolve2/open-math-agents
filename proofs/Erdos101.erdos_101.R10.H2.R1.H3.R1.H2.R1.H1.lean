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
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H2_R1.H1
  classical
  intro U C canon B sphere cap four p hp q hq hpq z g h T f P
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
  have hq0 : h q = 0 := sub_eq_zero.mpr (mul_comm _ _)
  let A := U \ T
  have nz (u : V3) (hu : u ∈ A) : h u ≠ 0 :=
    fun hh => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,hh⟩)
  have nz' (u : V3) (hu : u ∈ U) (hu' : h u ≠ 0) : u ∈ A :=
    mem_sdiff.mpr ⟨hu,fun h' => hu' (mem_filter.mp h').2⟩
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
  have nonzero (n : V3) (nc : canon n) : r n ≠ 0 ∨ s n ≠ 0 := by
    by_contra! h'
    have hh : (r n)^2 + (s n)^2 = (n 0 ^ 2 + n 1 ^ 2) * (d*d + e*e) := by
      unfold r s
      ring
    rw [h'.1,h'.2,nc.1] at hh
    exact hn (by linarith)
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
  have unique {u v : V3} (hu : u ∈ U) (hv : v ∈ U) (hg : g u = g v) (hh : h u = h v) : u = v := by
    change d * z u 0 + e * z u 1 = d * z v 0 + e * z v 1 at hg
    change d * z u 1 - e * z u 0 = d * z v 1 - e * z v 0 at hh
    have h₀ : z u 0 = z v 0 := by
      apply mul_left_cancel₀ hn
      linear_combination d * hg - e * hh
    have h₁ : z u 1 = z v 1 := by
      apply mul_left_cancel₀ hn
      linear_combination e * hg + d * hh
    exact stereo (sphere _ hu) (sphere _ hv) (sub_left_inj.mp h₀) (sub_left_inj.mp h₁)
  have inj : Set.InjOn f A := by
    intro u hu v hv he
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    have hx := (div_eq_div_iff (nz u hu) (nz v hv)).mp ha
    have hy := (div_eq_div_iff (nz u hu) (nz v hv)).mp hb
    have hh : h u = h v := by
      apply mul_left_cancel₀ ne
      change g q * h u = g q * h v
      linear_combination hy - hx
    apply unique (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 _ hh
    rw [hh] at ha
    exact (div_left_inj' (nz v hv)).mp ha
  have axis (x : V3) (hx : x ∈ U) (hx' : h x = 0)
      (φ : ℝ × ℝ → ℝ) (hf : ∀ u, φ (f u) = (g u - g x) / h u) (a : ℝ) :
      (P.filter fun y => φ y = a).card + 1 =
        (U.filter fun u => g u - g x = a * h u).card := by
    let D := A.filter fun u => φ (f u) = a
    have eq : (U.filter fun u => g u - g x = a * h u) = insert x D := by
      ext u
      constructor
      · intro hu
        obtain ⟨hu,he⟩ := mem_filter.mp hu
        by_cases hh : h u = 0
        · rw [hh,mul_zero] at he
          exact mem_insert.mpr (.inl (unique hu hx (sub_eq_zero.mp he) (hh.trans hx'.symm)))
        exact mem_insert.mpr (.inr (mem_filter.mpr ⟨nz' u hu hh,by rw [hf,div_eq_iff hh]; exact he⟩))
      intro hu
      rcases mem_insert.mp hu with rfl | hu
      · exact mem_filter.mpr ⟨hx,by rw [hx',mul_zero,sub_self]⟩
      obtain ⟨ha,he⟩ := mem_filter.mp hu
      rw [hf] at he
      exact mem_filter.mpr ⟨(mem_sdiff.mp ha).1,(div_eq_iff (nz u ha)).mp he⟩
    have hnx : x ∉ D := fun he => nz _ (mem_filter.mp he).1 hx'
    unfold P
    rw [eq,card_insert_of_notMem hnx,filter_image]
    exact congrArg (· + 1) (card_image_of_injOn (inj.mono (filter_subset _ _)))
  have fst := axis p hp hp0 Prod.fst (fun u => by rw [zp,sub_zero])
  have snd := axis q hq hq0 Prod.snd (fun _ => rfl)
  have bound (x : V3) (a : ℝ) : (U.filter fun u => g u - g x = a * h u).card ≤ 4 := by
    refine le_trans (card_le_card ?_) (plane 1 (-a) (-g x) (Or.inl one_ne_zero))
    intro u hu
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hu,by linarith⟩
  refine ⟨?_,inj,fun a => ⟨Nat.le_of_succ_le_succ ((fst a).le.trans (bound p a)),
    Nat.le_of_succ_le_succ ((snd a).le.trans (bound q a))⟩,?_⟩
  · simpa [T] using plane 0 1 0 (Or.inr one_ne_zero)
  intro u hu n hnc hub
  obtain ⟨hc,hm⟩ := four n hnc
  have hi := (eqB _ _ (mem_sdiff.mp hu).1).mp hub
  have rich (x : V3) (hx : x ∈ U) (hh : h x = 0) (hx' : x ∈ B n) :
      (U.filter fun v => g v - g x = (g u - g x) / h u * h v).card = 4 := by
    have hj := (eqB _ _ hx).mp hx'
    rw [hh,mul_zero,add_zero] at hj
    have nn : r n ≠ 0 := by
      intro he
      have hh' : s n ≠ 0 := (nonzero n hc).resolve_left (not_not.mpr he)
      apply mul_ne_zero hh' (nz u hu)
      rw [he] at hi hj
      linarith
    have eq : (U.filter fun v => g v - g x = (g u - g x) / h u * h v) = B n := by
      ext v
      by_cases hv : v ∈ U
      · rw [mem_filter,and_iff_right hv,eqB _ _ hv,div_mul_eq_mul_div,eq_div_iff (nz u hu)]
        constructor
        · intro H
          apply mul_right_cancel₀ (nz u hu)
          linear_combination r n * H + h v * hi + (h u - h v) * hj
        intro H
        apply mul_left_cancel₀ nn
        linear_combination h u * H - h v * hi - (h u - h v) * hj
      simp [B,hv]
    rw [eq,hm]
  constructor
  · intro hm'
    apply Nat.succ.inj
    apply (fst (f u).1).trans
    have he := rich p hp hp0 hm'
    rw [zp,sub_zero] at he
    simpa [f,zp] using he
  intro hm'
  exact Nat.succ.inj ((snd (f u).2).trans (rich q hq hq0 hm'))

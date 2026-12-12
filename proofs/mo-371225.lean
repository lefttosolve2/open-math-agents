import OMAStatements.S_mo_371225
open OMA.S_mo_371225 Set

private lemma transform {V : Type} [CommRing V] [PartialOrder V] [IsOrderedRing V]
    {J R : V → ℝ} {G : V → V → ℝ} {D : V → V → V → ℝ}
    {w h j : V} {m M : ℝ} (a : Data J R G D w h j m M) (z t : V) :
    D (h*z) (h*t) 1 + R (h*z*(h*t)) =
      D z t (h*h) - J (w*(h*h*(z*t))) - D h h (z*t) := by
  have hw := a.corr (h*h*(z*t))
  rw [a.symm w, a.prod, mul_one, mul_one, a.prod h h, a.prod z t,
    a.symm h w, a.symm z w, a.symm t w] at hw
  have hc := a.chain h (z*t)
  rw [a.prod, mul_one, mul_one, a.symm h (h*t), a.symm z (h*t),
    a.prod h t, a.prod h t z, a.symm t h, a.symm t z, a.chain t, a.chain z]
  simp only [mul_assoc, mul_left_comm, mul_comm] at hw hc ⊢
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_371225.main := by
  intro V _ _ _ J G
  constructor
  · rintro ⟨F,Z,hF,hZ,h1,h2,h0⟩ ⟨c,hc,h⟩
    have h' := h F Z hF hZ
    rw [h0] at h'
    exact (not_lt.mpr h') (by positivity)
  intro R D w h j m M a X _ _ _ K τ hK hk hτ hz
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hK.continuousOn
  have hd := hk x
  have hm := a.mp
  have hM := a.Mp
  refine ⟨m * (τ * K x) * (m / M),by positivity,?_⟩
  intro F Z hF hZ
  obtain ⟨z,hz0,hmass,he,hheat⟩ := hz F hF
  have haux (t : V) (ht : 0 ≤ t) : D (h*z) t 1 + R (h*z*t) ≤ J (F*t) := by
    let s := j*t
    have hs : 0 ≤ s := mul_nonneg a.jp ht
    have hhs : h*s = t := by unfold s; rw [← mul_assoc,a.inv,one_mul]
    have hzs := mul_nonneg hz0 hs
    have hE := he s
    rw [show h*F*s = F*t by rw [mul_comm h, mul_assoc, hhs]] at hE
    calc
      _ = D (h*z) (h*s) 1 + R (h*z*(h*s)) := by rw [hhs]
      _ ≤ J (F*t) := by
        rw [transform a]
        linarith [a.high _ hzs, a.sq h _ hzs]
  have hmass' : m / M * J F ≤ J z := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hM, mul_comm (J z), hmass]
    exact a.low F hF
  have ht := hheat (K x) (fun y => hx (mem_univ y)) Z hZ
  have hmz := a.pos Z hZ
  calc
    _ = m * (τ * K x * (m / M * J F) * J Z) := by ring
    _ ≤ m * (τ * K x * J z * J Z) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmass' (by positivity)) hmz) hm.le
    _ ≤ m * J (z*Z) := mul_le_mul_of_nonneg_left ht hm.le
    _ ≤ J (h*(z*Z)) := a.low _ (mul_nonneg hz0 hZ)
    _ = J (h*z*Z) := by rw [mul_assoc]
    _ ≤ G F Z := a.compare F _ hF haux Z hZ

import OMAStatements.S_mo_349735

namespace OMA.X_mo_349735

open OMA.S_mo_349735 Finset

private theorem diameter_card (s : Finset ℤ) (D : ℝ)
    (h : ∀ a ∈ s, ∀ b ∈ s, |(a : ℝ)-(b : ℝ)| ≤ D) :
    s.card ≤ ⌊D⌋₊+1 := by
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    have ha : a ∈ s := min'_mem _ _
    let index (b : ℤ) := (b-a).toNat
    have hindex (b : ℤ) (hb : b ∈ s) : (index b : ℤ) = b-a :=
      Int.toNat_of_nonneg (sub_nonneg.2 (min'_le _ _ hb))
    rw [← card_range (⌊D⌋₊+1)]
    apply card_le_card_of_injOn index
    · intro b hb
      have hcast : (index b : ℝ) = (b : ℝ)-(a : ℝ) := by
        exact_mod_cast hindex b hb
      apply mem_range.2
      exact Nat.lt_succ_of_le (Nat.le_floor (hcast.symm ▸ (le_abs_self _).trans (h b hb a ha)))
    · intro b hb c hc he
      have hb' := hindex b hb
      have hc' := hindex c hc
      omega
  · simp [not_nonempty_iff_eq_empty.1 hs]

private noncomputable def coordinateBox (T : ℝ) : Finset ℤ :=
  Icc (-(⌊2*T⌋₊ : ℤ)) (⌊2*T⌋₊ : ℤ)

private theorem box_card (T : ℝ) : (coordinateBox T).card = 2*⌊2*T⌋₊+1 := by
  unfold coordinateBox
  rw [Int.card_Icc]
  omega

private theorem annulus_coordinates {T : ℝ} {x : GaussianInt} (hx : x ∈ annulus T) :
    x.re ∈ coordinateBox T ∧ x.im ∈ coordinateBox T ∧ T < ‖(x : ℂ)‖ := by
  classical
  unfold annulus at hx
  obtain ⟨hmem, hnorm⟩ := mem_filter.1 hx
  obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.1 hmem
  exact ⟨(mem_product.1 hab).1,(mem_product.1 hab).2,hnorm.1⟩

private theorem large_component (w : ℂ) (p : ℝ) (hp : 0 < p) (hw : p ≤ ‖w‖) :
    p ≤ Real.sqrt 2 * |w.re| ∨ p ≤ Real.sqrt 2 * |-w.im| := by
  rw [abs_neg]
  by_contra! h
  have h₁ := (sq_lt_sq₀ (show 0 ≤ Real.sqrt 2*|w.re| by positivity) hp.le).2 h.1
  have h₂ := (sq_lt_sq₀ (show 0 ≤ Real.sqrt 2*|w.im| by positivity) hp.le).2 h.2
  rw [mul_pow,Real.sq_sqrt (by norm_num),sq_abs] at h₁ h₂
  have hs := (sq_le_sq₀ hp.le (norm_nonneg w)).2 hw
  rw [Complex.sq_norm,Complex.normSq_apply] at hs
  nlinarith only [h₁,h₂,hs]

private theorem slice (T M p : ℝ) (hp : 0 < p) (w : ℂ) (hw : p ≤ ‖w‖) :
    ((annulus T).filter fun x : GaussianInt => |((x : ℂ)*w).re| ≤ M).card ≤
      (2*⌊2*T⌋₊+1)*(⌊2*Real.sqrt 2*M/p⌋₊+1) := by
  classical
  obtain ⟨o,ho⟩ : ∃ o : Bool, p ≤ Real.sqrt 2 * |if o then w.re else -w.im| := by
    rcases large_component w p hp hw with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  let a := if o then w.re else -w.im
  let b := if o then -w.im else w.re
  let vary (x : GaussianInt) : ℤ := if o then x.re else x.im
  let fixed (x : GaussianInt) : ℤ := if o then x.im else x.re
  let A := (annulus T).filter fun x : GaussianInt => |((x : ℂ)*w).re| ≤ M
  let D := 2*Real.sqrt 2*M/p
  have hlin (x : GaussianInt) : ((x : ℂ)*w).re = a*(vary x : ℝ)+b*(fixed x : ℝ) := by
    cases o <;>
      simp only [a,b,vary,fixed, Bool.false_eq_true, if_false, if_true,
        Complex.mul_re, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im] <;> ring
  have hfixed : Set.MapsTo fixed (A : Set GaussianInt) (coordinateBox T : Set ℤ) := by
    intro x hx
    have hx' : x ∈ A := hx
    obtain ⟨hr,hi,_⟩ := annulus_coordinates (mem_filter.1 hx').1
    cases o
    · exact hr
    · exact hi
  have hslice (j : ℤ) : (A.filter fun x => fixed x = j).card ≤ ⌊D⌋₊+1 := by
    let S := A.filter fun x => fixed x = j
    have hinj : Set.InjOn vary (S : Set GaussianInt) := by
      intro x hx y hy he
      have hx' : x ∈ S := hx
      have hy' : y ∈ S := hy
      have hf := (mem_filter.1 hx').2.trans (mem_filter.1 hy').2.symm
      cases o
      · exact Zsqrtd.ext hf he
      · exact Zsqrtd.ext he hf
    rw [← card_image_of_injOn hinj]
    apply diameter_card
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.1 hx
    obtain ⟨v,hv,rfl⟩ := mem_image.1 hy
    have hf := (mem_filter.1 hu).2.trans (mem_filter.1 hv).2.symm
    have hu' := (mem_filter.1 (mem_filter.1 hu).1).2
    have hv' := (mem_filter.1 (mem_filter.1 hv).1).2
    have huvl : |a| * |(vary u : ℝ)-(vary v : ℝ)| ≤ 2*M := by
      calc
        _ = |((u : ℂ)*w).re - ((v : ℂ)*w).re| := by
          rw [← abs_mul,hlin,hlin,hf]
          congr 1
          ring
        _ ≤ |((u : ℂ)*w).re|+|((v : ℂ)*w).re| := abs_sub _ _
        _ ≤ _ := by linarith
    apply (le_div_iff₀ hp).2
    calc
      _ ≤ |(vary u : ℝ)-(vary v : ℝ)| *(Real.sqrt 2 * |a|) :=
        mul_le_mul_of_nonneg_left ho (abs_nonneg _)
      _ = Real.sqrt 2*(|a| * |(vary u : ℝ)-(vary v : ℝ)|) := by ring
      _ ≤ Real.sqrt 2*(2*M) := mul_le_mul_of_nonneg_left huvl (Real.sqrt_nonneg _)
      _ = _ := by ring
  change A.card ≤ _
  calc
    A.card = ∑ j ∈ coordinateBox T, (A.filter fun x => fixed x = j).card :=
      card_eq_sum_card_fiberwise hfixed
    _ ≤ ∑ _j ∈ coordinateBox T, (⌊D⌋₊+1) := sum_le_sum fun j _ => hslice j
    _ = _ := by simp [box_card, D]

theorem result : type_of% @OMA.S_mo_349735.main := by
  intro T₁ T₂ M k _ h₂ _ _
  classical
  unfold count
  calc
    _ ≤ ∑ z ∈ annulus T₂, (2*⌊2*T₁⌋₊+1)*(⌊2*Real.sqrt 2*M/T₂^k⌋₊+1) := by
      apply sum_le_sum
      intro z hz
      have hn := (annulus_coordinates hz).2.2
      apply slice T₁ M (T₂^k) (pow_pos h₂ _) ((z : ℂ)^k)
      rw [norm_pow]
      exact pow_le_pow_left₀ h₂.le hn.le _
    _ = _ := by simp

end OMA.X_mo_349735

theorem OMA.solution : type_of% @OMA.S_mo_349735.main := OMA.X_mo_349735.result

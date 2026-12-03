import OMAStatements.S_mo_115675

namespace P

open ComplexConjugate Real Finset
open scoped BigOperators Real

noncomputable def dr (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ)*Complex.I)

noncomputable def ep (r t : ℝ) : ℂ :=
  (r : ℂ)*dr t

noncomputable def nA (a b : ℝ) : ℝ :=
  if 0 ≤ a then a - b else a+b

lemma nAb {a b : ℝ} (h : |a| ≤ b) (hb : b ≤ π / 2) :
    -(π / 2) ≤ nA a b ∧ nA a b ≤ π / 2 := by
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp h
  unfold nA
  split <;> constructor <;> linarith

lemma eRe (r t : ℝ) : (ep r t).re=r*cos t := by
  simp [ep,dr,Complex.mul_re,Complex.exp_ofReal_mul_I_re]

lemma eIm (r t : ℝ) : (ep r t).im=r*sin t := by
  simp [ep,dr,Complex.mul_im,Complex.exp_ofReal_mul_I_im]

lemma pMn {w x y : ℂ} (hw : 0 ≤ w.re) (hx : x.re ≤ y.re)
    (hy : w.im*x.im ≤ w.im*y.im) :
    (conj w*x).re ≤ (conj w*y).re := by
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]
  exact add_le_add (mul_le_mul_of_nonneg_left hx hw) hy

/-- The ep whose angle is closer to zero gives an antipodal pair whose
projections are dominated by those of the original pair in the right half-plane. -/
lemma cEp {r a b : ℝ} (hr : 0 ≤ r) (ha : |a| ≤ b)
    (hb : b ≤ π / 2) (w : ℂ) (hw : 0 ≤ w.re) {s : ℝ}
    (hs : s=1 ∨ s=-1) :
    ∃ e : ℝ,(e=1 ∨ e=-1) ∧
      (conj w*((s : ℂ)*ep r (nA a b))).re ≤
      (conj w*ep r (a+e*b)).re := by
  let p := ep r (a - b)
  let q := ep r (a+b)
  have toPlus (z : ℂ) (hz : (conj w*z).re ≤ (conj w*q).re) :
      ∃ e : ℝ,(e=1 ∨ e=-1) ∧
        (conj w*z).re ≤ (conj w*ep r (a+e*b)).re :=
    ⟨1,Or.inl rfl,by simpa [q] using hz⟩
  have toMinus (z : ℂ) (hz : (conj w*z).re ≤ (conj w*p).re) :
      ∃ e : ℝ,(e=1 ∨ e=-1) ∧
        (conj w*z).re ≤ (conj w*ep r (a+e*b)).re :=
    ⟨-1,Or.inr rfl,by simpa [p,sub_eq_add_neg] using hz⟩
  have hb₀ : 0 ≤ b := (abs_nonneg a).trans ha
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  have ca : 0 ≤ cos a := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith) (by linarith)
  have cb : 0 ≤ cos b := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith) hb
  have hre : 0 ≤ p.re+q.re := by
    dsimp [p,q]
    rw [eRe,eRe,← mul_add,cos_sub,cos_add]
    have hc : cos a*cos b+sin a*sin b +
        (cos a*cos b - sin a*sin b) =
        2*(cos a*cos b) := by ring
    rw [hc]
    exact mul_nonneg hr (mul_nonneg zero_le_two (mul_nonneg ca cb))
  have him : p.im+q.im=r*(2*(sin a*cos b)) := by
    dsimp [p,q]
    rw [eIm,eIm,← mul_add,sin_sub,sin_add]
    ring
  have hpim : p.im ≤ 0 := by
    dsimp [p]
    rw [eIm]
    apply mul_nonpos_of_nonneg_of_nonpos hr
    exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  have hqim : 0 ≤ q.im := by
    dsimp [q]
    rw [eIm]
    exact mul_nonneg hr (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have nearRe : 0 ≤ (ep r (nA a b)).re := by
    rw [eRe]
    exact mul_nonneg hr (cos_nonneg_of_mem_Icc (nAb ha hb))
  by_cases h : 0 ≤ a
  · have hp : 0 ≤ p.re := by simpa [p,nA,h] using nearRe
    have hsum : 0 ≤ p.im+q.im := by
      rw [him]
      exact mul_nonneg hr (mul_nonneg zero_le_two
        (mul_nonneg (sin_nonneg_of_nonneg_of_le_pi h (by linarith)) cb))
    rcases hs with rfl | rfl
    · simpa [nA,h,p] using toMinus p le_rfl
    · simp only [nA,if_pos h,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul]
      change ∃ e : ℝ,(e=1 ∨ e=-1) ∧
        (conj w*-p).re ≤ (conj w*ep r (a+e*b)).re
      by_cases hi : 0 ≤ w.im
      · exact toPlus (-p) (pMn hw (by simp; linarith)
          (mul_le_mul_of_nonneg_left (by simp; linarith) hi))
      · exact toMinus (-p) (pMn hw (by simp; linarith)
          (mul_le_mul_of_nonpos_left (by simp; linarith) (le_of_not_ge hi)))
  · have hq : 0 ≤ q.re := by simpa [q,nA,h] using nearRe
    have hsum : p.im+q.im ≤ 0 := by
      rw [him]
      exact mul_nonpos_of_nonneg_of_nonpos hr (mul_nonpos_of_nonneg_of_nonpos zero_le_two
        (mul_nonpos_of_nonpos_of_nonneg
          (sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_ge h) (by linarith)) cb))
    rcases hs with rfl | rfl
    · exact ⟨1,Or.inl rfl,by simp [nA,h]⟩
    · simp only [nA,if_neg h,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul]
      change ∃ e : ℝ,(e=1 ∨ e=-1) ∧
        (conj w*-q).re ≤ (conj w*ep r (a+e*b)).re
      by_cases hi : 0 ≤ w.im
      · exact toPlus (-q) (pMn hw (by simp; linarith)
          (mul_le_mul_of_nonneg_left (by simp; linarith) hi))
      · exact toMinus (-q) (pMn hw (by simp; linarith)
          (mul_le_mul_of_nonpos_left (by simp; linarith) (le_of_not_ge hi)))

lemma aBd {n : ℕ} (r a b : Fin n → ℝ)
    (hr : ∀ i,0 ≤ r i) (hab : ∀ i,|a i| ≤ b i ∧ b i ≤ π / 2)
    (h : ∀ e : Fin n → ℝ,(∀ i,e i=1 ∨ e i=-1) →
      ‖∑ i,ep (r i) (a i+e i*b i)‖ ≤ 1)
    (s : Fin n → ℝ) (hs : ∀ i,s i=1 ∨ s i=-1) :
    ‖∑ i,(s i : ℂ)*ep (r i) (nA (a i) (b i))‖ ≤ 1 := by
  let z (t : Fin n → ℝ) := ∑ i,(t i : ℂ)*ep (r i) (nA (a i) (b i))
  have right (t : Fin n → ℝ) (ht : ∀ i,t i=1 ∨ t i=-1)
      (hw : 0 ≤ (z t).re) : ‖z t‖ ≤ 1 := by
    choose e he hproj using fun i =>
      cEp (hr i) (hab i).1 (hab i).2 (z t) hw (ht i)
    have hsum : (conj (z t)*z t).re ≤
        (conj (z t)*∑ i,ep (r i) (a i+e i*b i)).re := by
      conv_lhs => arg 1; arg 2; change ∑ i,(t i : ℂ)*ep (r i) (nA (a i) (b i))
      simp only [mul_sum,Complex.re_sum]
      exact sum_le_sum (fun i _ => hproj i)
    rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,← Complex.sq_norm] at hsum
    have hp : ‖z t‖ ^ 2 ≤ ‖z t‖ := calc
      _ ≤ _ := hsum
      _ ≤ ‖conj (z t)*∑ i,ep (r i) (a i+e i*b i)‖ := Complex.re_le_norm _
      _ ≤ ‖z t‖ := by
        rw [norm_mul,Complex.norm_conj]
        exact mul_le_of_le_one_right (norm_nonneg _) (h e he)
    nlinarith [norm_nonneg (z t)]
  change ‖z s‖ ≤ 1
  by_cases hz : 0 ≤ (z s).re
  · exact right s hs hz
  · have hneg : z (fun i => -s i)=-z s := by
      simp [z,sum_neg_distrib]
    have hh := right (fun i => -s i)
      (fun i => by rcases hs i with hi | hi <;> simp [hi])
      (by rw [hneg,Complex.neg_re]; exact neg_nonneg.mpr (le_of_not_ge hz))
    simpa [hneg] using hh

lemma dAd (x y : ℝ) : dr (x+y)=dr x*dr y := by
  simp [dr,add_mul,Complex.exp_add]

lemma dPi (x : ℝ) : dr (x+π)=-dr x := by
  rw [dAd]
  simp [dr,Complex.exp_pi_mul_I]

lemma nDs {x y : ℝ} (h₀ : x ≤ y) (hπ : y - x ≤ π) :
    ‖dr (-x) - dr (-y)‖=2*sin ((y - x) / 2) := by
  have he : dr (-x)=dr (-y)*dr (y - x) := by
    rw [← dAd]
    congr 1
    ring
  rw [he,← mul_sub_one,norm_mul]
  simp only [dr,Complex.norm_exp_ofReal_mul_I,one_mul]
  rw [mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,norm_eq_abs]
  exact abs_of_nonneg (mul_nonneg zero_le_two
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])))

lemma hGs {n : ℕ} (a : ℕ → ℝ) :
    ∑ j ∈ range n,(a (j+1) - a j) / 2=(a n - a 0) / 2 := by
  rw [← sum_div,sum_range_sub]

/-- Discrete summation by parts with the boundary term handled by the
simultaneous sign change of the vertex and its dr. -/
lemma eSm {n : ℕ} (p u : ℕ → ℂ) (h : p n*u n=p 0*u 0) :
    (∑ j ∈ range n,(p (j+1) - p j)*u j) =
    ∑ j ∈ range n,p (j+1)*(u j - u (j+1)) := by
  have ht : (∑ j ∈ range n,(p (j+1)*u (j+1) - p j*u j))=0 := by
    rw [sum_range_sub (fun j => p j*u j),h,sub_self]
  calc
    _=∑ j ∈ range n,(p (j+1)*(u j - u (j+1)) +
        (p (j+1)*u (j+1) - p j*u j)) := by
      apply sum_congr rfl
      intro j _
      ring
    _=_ := by rw [sum_add_distrib,ht,add_zero]

lemma sSm {n : ℕ} (hn : 0 < n) (d : ℕ → ℝ)
    (hd : ∀ j ∈ range n,d j ∈ Set.Icc 0 π)
    (hs : ∑ j ∈ range n,d j=π / 2) :
    ∑ j ∈ range n,sin (d j) ≤ (n : ℝ)*sin (π / (2*n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hweights : ∑ _j ∈ range n,(n : ℝ)⁻¹=1 := by
    simp [ne_of_gt hn']
  have hj := ConcaveOn.le_map_sum strictConcaveOn_sin_Icc.concaveOn
    (w := fun _j : ℕ => (n : ℝ)⁻¹) (p := d)
    (fun _ _ => inv_nonneg.mpr hn'.le) hweights hd
  simp only [smul_eq_mul,← mul_sum,hs] at hj
  rw [show (n : ℝ)⁻¹*(π / 2)=π / (2*n) by
    rw [div_mul_eq_div_div,div_eq_inv_mul (π / 2)]] at hj
  rw [← div_eq_inv_mul] at hj
  simpa [mul_comm] using (div_le_iff₀ hn').mp hj

lemma sBd {n : ℕ} (hn : 0 < n) (r t : Fin n → ℝ)
    (ht : ∀ i,-(π / 2) ≤ t i ∧ t i ≤ π / 2)
    (hm : Monotone t)
    (h : ∀ s : Fin n → ℝ,(∀ i,s i=1 ∨ s i=-1) →
      ‖∑ i,(s i : ℂ)*ep (r i) (t i)‖ ≤ 1) :
    ∑ i,r i ≤ (n : ℝ)*sin (π / (2*n)) := by
  let first : Fin n := ⟨0,hn⟩
  let a (j : ℕ) := if hj : j < n then t ⟨j,hj⟩ else t first+π
  let R (j : ℕ) := if hj : j < n then r ⟨j,hj⟩ else 0
  let p (j : ℕ) := ∑ i : Fin n,if i.val < j then ep (r i) (t i) else -ep (r i) (t i)
  let u (j : ℕ) := dr (-(a j))
  let d (j : ℕ) := (a (j+1) - a j) / 2
  have ha (i : Fin n) : a i.val=t i := dif_pos i.isLt
  have ha₀ : a 0=t first := ha first
  have han : a n=t first+π := dif_neg (Nat.lt_irrefl n)
  have hR (i : Fin n) : R i.val=r i := dif_pos i.isLt
  have hp (j : ℕ) : ‖p j‖ ≤ 1 := by
    specialize h (fun i => if i.val < j then 1 else -1)
      (fun i => by split <;> simp)
    simpa only [p,apply_ite (fun x : ℝ => (x : ℂ)),ite_mul,Complex.ofReal_one,
      Complex.ofReal_neg,one_mul,neg_one_mul] using h
  have hp_end : p n=-p 0 := by
    simp [p,sum_neg_distrib]
  have hu_end : u n=-u 0 := by
    dsimp [u]
    rw [han,ha₀,show -(t first+π)=-(t first) - π by ring]
    have hh := dPi (-(t first) - π)
    rw [sub_add_cancel] at hh
    exact neg_eq_iff_eq_neg.mp hh.symm
  have hstep (j : ℕ) (hj : j < n) :
      p (j+1) - p j=(2 : ℂ)*ep (R j) (a j) := by
    let i : Fin n := ⟨j,hj⟩
    dsimp only [p]
    rw [← sum_sub_distrib,sum_eq_single i]
    · simp [i,hR i,ha i,two_mul]
    · intro k _ hki
      have hne : k.val ≠ j := fun he => hki (Fin.ext he)
      by_cases hkj : k.val < j
      · simp [hkj,show k.val < j+1 by omega]
      · simp [hkj,show ¬ k.val < j+1 by omega]
    · simp
  have hangle (j : ℕ) (hj : j < n) :
      0 ≤ a (j+1) - a j ∧ a (j+1) - a j ≤ π := by
    let i : Fin n := ⟨j,hj⟩
    change 0 ≤ a (j+1) - a i.val ∧ a (j+1) - a i.val ≤ π
    rw [ha]
    by_cases hj' : j+1 < n
    · let k : Fin n := ⟨j+1,hj'⟩
      change 0 ≤ a k.val - t i ∧ a k.val - t i ≤ π
      rw [ha]
      exact ⟨sub_nonneg.mpr (hm (show i ≤ k by exact Nat.le_succ j)),
        by linarith [(ht i).1,(ht k).2]⟩
    · have hjn : j+1=n := by omega
      rw [hjn,han]
      have hfirst := hm (show first ≤ i from Nat.zero_le j)
      exact ⟨by linarith [(ht first).1,(ht i).2],by linarith⟩
  have hds : ∑ j ∈ range n,d j=π / 2 := by
    dsimp only [d]
    rw [hGs,han,ha₀]
    ring
  have hedge (j : ℕ) (hj : j < n) : ((p (j+1) - p j)*u j).re=2*R j := by
    rw [hstep j hj]
    have hd : dr (a j)*dr (-(a j))=1 := by
      rw [← dAd,add_neg_cancel]
      simp [dr]
    simp [u,ep,mul_assoc,hd,Complex.mul_re]
  have sumR : ∑ j ∈ range n,R j=∑ i,r i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl (fun i _ => hR i)
  have hmain : 2*(∑ i,r i) ≤ 2*∑ j ∈ range n,sin (d j) := calc
    _=(∑ j ∈ range n,(p (j+1) - p j)*u j).re := by
      rw [Complex.re_sum,← sumR,mul_sum]
      exact sum_congr rfl (fun j hj => (hedge j (mem_range.mp hj)).symm)
    _=∑ j ∈ range n,(p (j+1)*(u j - u (j+1))).re := by
      rw [eSm p u (by rw [hp_end,hu_end,neg_mul_neg]),Complex.re_sum]
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      obtain ⟨h₀,hπ⟩ := hangle j (mem_range.mp hj)
      have hchord : ‖u j - u (j+1)‖=2*sin (d j) :=
        nDs (sub_nonneg.mp h₀) hπ
      calc
        _ ≤ ‖p (j+1)*(u j - u (j+1))‖ := Complex.re_le_norm _
        _ ≤ 2*sin (d j) := by
          rw [norm_mul,← hchord]
          exact mul_le_of_le_one_left (norm_nonneg _) (hp _)
  have hs := sSm hn d (fun j hj => by
    obtain ⟨h₀,hπ⟩ := hangle j (mem_range.mp hj)
    exact ⟨by dsimp [d]; linarith,by dsimp [d]; linarith [pi_pos]⟩) hds
  linarith

lemma sRx {n : ℕ} (hn : 0 < n) (r t : Fin n → ℝ)
    (ht : ∀ i,-(π / 2) ≤ t i ∧ t i ≤ π / 2)
    (h : ∀ s : Fin n → ℝ,(∀ i,s i=1 ∨ s i=-1) →
      ‖∑ i,(s i : ℂ)*ep (r i) (t i)‖ ≤ 1) :
    ∑ i,r i ≤ (n : ℝ)*sin (π / (2*n)) := by
  let σ := Tuple.sort t
  have hsum : ∑ i,r (σ i)=∑ i,r i := Equiv.sum_comp σ r
  rw [← hsum]
  apply sBd hn (r ∘ σ) (t ∘ σ) (fun i => ht (σ i)) (Tuple.monotone_sort t)
  intro s hs
  have hh := h (s ∘ σ.symm) (fun i => hs (σ.symm i))
  have he := Equiv.sum_comp σ (fun i => ((s ∘ σ.symm) i : ℂ)*ep (r i) (t i))
  simp only [Function.comp_apply,Equiv.symm_apply_apply] at he hh ⊢
  rwa [he]

end P
open P Real Finset in
open scoped Real in

theorem OMA.solution : type_of% @OMA.S_mo_115675.main := by
  intro n hn r α β hr hab h
  apply sRx hn r
    (fun i => nA (α i) (β i))
    (fun i => nAb (hab i).1 (hab i).2)
  exact aBd r α β (fun i => (hr i).le) hab h

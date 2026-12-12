import OMAStatements.S_mo_312076

namespace OMA.S_mo_312076
open Finset
noncomputable section

private lemma repeated {t k p : ℕ} (hk : 2 ≤ k) (ht : k < t) (hp : p.Prime)
    (a : Fin t → Bool → ℕ)
    (ha : ∀ i b j c, (i, b) ≠ (j, c) → Nat.Coprime (a i b) (a j c)) :
    ∃ u v : Index t k, u ≠ v ∧ tensor a u = tensor a v ∧ p.Coprime (tensor a u) := by
  classical
  have uniq {i b j c} (hi : p ∣ a i b) (hj : p ∣ a j c) : (i,b) = (j,c) := by
    by_contra h
    exact hp.ne_one ((Nat.Coprime.of_dvd hi hj (ha i b j c h)).eq_one_of_dvd (dvd_refl _))
  have good : ∀ i, ∃ b, ¬ p ∣ a i b := by
    intro i
    by_cases h : p ∣ a i false
    · exact ⟨true, fun h' => by simpa using uniq h h'⟩
    exact ⟨false, h⟩
  choose g hg using good
  have both : ∃ i, ∀ b, ¬ p ∣ a i b := by
    by_contra! h
    obtain ⟨b,hb⟩ := h ⟨0, by omega⟩
    obtain ⟨c,hc⟩ := h ⟨1, by omega⟩
    have he := congrArg (fun q : Fin t × Bool => q.1.val) (uniq hb hc)
    exact Nat.zero_ne_one he
  obtain ⟨i,hi⟩ := both
  let x : Fin k := ⟨0, by omega⟩
  let y : Fin k := ⟨1, by omega⟩
  have hxy : x ≠ y := by simp [x,y]
  let u : Index t k := fun j d => if j = x ∧ d = i then !(g d) else g d
  refine ⟨u, fun j => u (Equiv.swap x y j), ?_, ?_, ?_⟩
  · intro he
    have e := congrFun (congrFun he x) i
    simp [u, hxy.symm] at e
  · exact (Equiv.prod_comp (Equiv.swap x y) (fun j => ∏ d, a d (u j d))).symm
  · apply Nat.coprime_prod_right_iff.mpr
    intro j _
    apply Nat.coprime_prod_right_iff.mpr
    intro d _
    apply hp.coprime_iff_not_dvd.mpr
    by_cases h : d = i
    · subst d
      exact hi _
    simp [u, h, hg]

private lemma quarter {ι : Type} [Fintype ι] {p : ℕ} {w : ι → ℕ} {f : ℝ}
    {u v : ι} (huv : u ≠ v) (hw : w u = w v) (hf : BoxBound p w f) :
    1/4 ≤ f := by
  classical
  let l : ι → ℝ := fun i => if i = v then 1/2 else 0
  let h : ι → ℝ := fun i => if i = u then 1/2 else 1
  have empty : ((range p).filter fun j => ∀ i,
      (((j * w i) % p : ℕ) : ℝ) / p ∈ Set.Ico (l i) (h i)) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro j _ hj
    have h₁ := (hj u).2
    have h₂ := (hj v).1
    simp only [h, l, if_true, hw] at h₁ h₂
    exact (not_lt.mpr h₂) h₁
  have length : ∀ i, h i - l i =
      (if i = u then (1:ℝ)/2 else 1) * (if i = v then (1:ℝ)/2 else 1) := by
    intro i
    by_cases hi : i = u
    · subst i
      norm_num [h,l,huv]
    by_cases hv : i = v <;> norm_num [h,l,hi,hv,huv.symm]
  have valid : ∀ i, 0 ≤ l i ∧ l i < h i ∧ h i ≤ 1 := by
    intro i
    by_cases hi : i = u
    · subst i
      norm_num [h,l,huv]
    by_cases hv : i = v <;> norm_num [h,l,hi,hv,huv.symm]
  have bound := hf l h valid
  simp_rw [length] at bound
  rw [empty, prod_mul_distrib] at bound
  norm_num [Finset.prod_ite_eq'] at bound
  exact bound

private lemma half {t : ℕ} {f : ℝ} (ht : 1 ≤ t) (hf : 1/4 ≤ f) :
    1/2 ≤ f ^ ((2:ℝ) ^ t)⁻¹ := by
  apply (Real.le_rpow_inv_iff_of_pos (by norm_num) (by linarith) (by positivity)).mpr
  have h : (2:ℝ) ^ 1 ≤ (2:ℝ)^t := pow_le_pow_right₀ (by norm_num) ht
  have e := Real.rpow_le_rpow_of_exponent_ge (x := (1:ℝ)/2) (by norm_num)
    (by norm_num) h
  norm_num at e
  exact e.trans hf

private lemma lift {p : ℕ} [NeZero p] (z : ZMod p) :
    ∃ r : ℤ, (r : ZMod p) = z ∧ 2 * |r| ≤ (p : ℤ) := by
  have h := z.val_lt
  by_cases hc : 2 * z.val ≤ p
  · refine ⟨z.val, by simp, ?_⟩
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    omega
  · refine ⟨(z.val : ℤ) - p, by simp, ?_⟩
    rw [abs_of_nonpos (by omega)]
    omega

private lemma independent {ι : Type} {p : ℕ} (hp : p.Prime) {w : ι → ℕ}
    {u v : ι} (huv : u ≠ v) (hw : w u = w v) (hc : p.Coprime (w u)) :
    ∃ (m : ZMod p) (r : ι → ℤ), m ≠ 0 ∧
      (∀ i, (r i : ZMod p) = m * w i) ∧
      (∀ i, 2 * |r i| ≤ (p : ℤ) + 1) ∧
      (r u : ℝ) * w v ≠ (r v : ℝ) * w u := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hwp := hp.coprime_iff_not_dvd.mp hc
  have hx : (w u : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).mp hwp
  let q := p / 2
  have hq : 0 < q ∧ q < p ∧ 2 * q ≤ p ∧ p ≤ 2 * q + 1 := by
    dsimp [q]
    omega
  have hq' : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hq.1 hq.2.1
  let m : ZMod p := q / (w u : ZMod p)
  have hmu : m * w u = (q : ZMod p) := div_mul_cancel₀ _ hx
  choose s hs hs' using fun i => lift (m * (w i : ZMod p))
  let r : ι → ℤ := fun i => if i = u then (q:ℤ) else if i = v then (q:ℤ) - p else s i
  refine ⟨m, r, div_ne_zero hq' hx, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = u
    · subst i
      simp [r,hmu]
    by_cases hv : i = v
    · subst i
      simp [r,huv.symm,← hw,hmu]
    simp [r,hi,hv,hs]
  · intro i
    dsimp [r]
    split_ifs
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_nonpos (by omega)]
      omega
    · have := hs' i
      omega
  · have hw₀ : w u ≠ 0 := fun h => hwp (h ▸ dvd_zero p)
    have hw₁ : (w u : ℝ) ≠ 0 := by exact_mod_cast hw₀
    have hp₁ : (p : ℝ) ≠ 0 := by positivity
    simp only [r, if_true, if_neg huv.symm, ← hw, Int.cast_natCast, Int.cast_sub]
    intro he
    apply hp₁
    linarith [mul_right_cancel₀ hw₁ he]

end
end OMA.S_mo_312076

open OMA.S_mo_312076 in
theorem OMA.solution : type_of% @OMA.S_mo_312076.main := by
  intro t k p hk ht hp a ha w f hf
  obtain ⟨u,v,huv,hw,hc⟩ := repeated hk ht hp a ha
  have hfour := quarter huv hw hf
  obtain ⟨m,r,hm,hr,hb,hd⟩ := independent hp huv hw hc
  refine ⟨hfour, m, r, hm, hr, ?_, u,v,hd⟩
  intro i
  have h : 2 * |(r i : ℝ)| ≤ (p : ℝ) + 1 := by exact_mod_cast hb i
  have ht' : 1 ≤ t := by omega
  linarith [mul_le_mul_of_nonneg_left (half ht' hfour) (Nat.cast_nonneg (α := ℝ) p)]

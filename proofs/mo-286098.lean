import OMAStatements.S_mo_286098

open OMA.S_mo_286098
open Filter Set
open scoped Topology

namespace OMA.P_mo_286098

lemma abs_mid (x t : ℝ) : 2 * |x| ≤ |x+t| + |x-t| := by
  have h := abs_add_le (x+t) (x-t)
  rw [show x+t+(x-t) = 2*x by ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  exact h

lemma max_mid (x y t u : ℝ) :
    2 * max 0 (max x y) ≤ max 0 (max (x+t) (y+u)) + max 0 (max (x-t) (y-u)) := by
  have ha : 0 ≤ max 0 (max (x+t) (y+u)) := le_max_left .. 
  have hb : 0 ≤ max 0 (max (x-t) (y-u)) := le_max_left ..
  have hc : x+t ≤ max 0 (max (x+t) (y+u)) := (le_max_left ..).trans (le_max_right ..)
  have hd : x-t ≤ max 0 (max (x-t) (y-u)) := (le_max_left ..).trans (le_max_right ..)
  have he : y+u ≤ max 0 (max (x+t) (y+u)) := (le_max_right ..).trans (le_max_right ..)
  have hf : y-u ≤ max 0 (max (x-t) (y-u)) := (le_max_right ..).trans (le_max_right ..)
  rcases le_total x y with h|h
  · rw [max_eq_right h]
    rcases le_total 0 y with h'|h' <;> simp [max_eq_right, max_eq_left, h', h] <;> linarith
  · rw [max_eq_left h]
    rcases le_total 0 x with h'|h' <;> simp [max_eq_right, max_eq_left, h', h] <;> linarith

lemma no_diff (f : ℝ → ℝ) (h : ∀ t > 0, 2*t ≤ f t + f (-t) - 2*f 0) :
    ¬ DifferentiableAt ℝ f 0 := by
  intro hd
  have ha := hd.hasDerivAt
  have ha' : HasDerivAt f (deriv f 0) (-(0:ℝ)) := by simpa using ha
  have hb := ha'.comp (0:ℝ) (hasDerivAt_neg (x := (0:ℝ)))
  simp only [neg_zero, Function.comp_def, mul_neg, mul_one] at hb
  have h1 := ha.tendsto_slope_zero_right
  have h2 := hb.tendsto_slope_zero_right
  simp only [zero_add, neg_zero, smul_eq_mul] at h1 h2
  have hh := h1.add h2
  rw [add_neg_cancel] at hh
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hh' : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 2 ≤
      t⁻¹ * (f t - f 0) + t⁻¹ * (f (-t) - f 0) := by
    filter_upwards [hpos] with t ht
    rw [← mul_add, ← div_eq_inv_mul, le_div_iff₀ ht]
    linarith [h t ht]
  have := ge_of_tendsto hh hh'
  norm_num at this

lemma nd (p : ℝ × ℝ) (hp : p.1 = 0 ∨ p.2 = 0 ∨ p.1 = p.2) :
    ¬ DifferentiableAt ℝ F p := by
  rcases p with ⟨x,y⟩
  intro hd
  have hx : DifferentiableAt ℝ (fun t : ℝ => F (x+t,y)) 0 := by
    have hd' : DifferentiableAt ℝ F ((fun t : ℝ => (x+t,y)) 0) := by simpa using hd
    have h := hd'.comp 0 (show DifferentiableAt ℝ (fun t : ℝ => (x+t,y)) 0 by fun_prop)
    simpa [Function.comp_def] using h
  have hy : DifferentiableAt ℝ (fun t : ℝ => F (x,y+t)) 0 := by
    have hd' : DifferentiableAt ℝ F ((fun t : ℝ => (x,y+t)) 0) := by simpa using hd
    have h := hd'.comp 0 (show DifferentiableAt ℝ (fun t : ℝ => (x,y+t)) 0 by fun_prop)
    simpa [Function.comp_def] using h
  change x = 0 ∨ y = 0 ∨ x = y at hp
  rcases hp with h|h|h
  · apply no_diff _ _ hx
    intro t ht
    have a := abs_mid (x-y) t
    have b := max_mid x y t 0
    subst x
    simp [F, abs_of_pos ht] at a b ⊢
    ring_nf at a b ⊢
    try simp at a b ⊢
    linarith
  · apply no_diff _ _ hy
    intro t ht
    have a := abs_mid (x-y) t
    have b := max_mid x y 0 t
    subst y
    simp [F, abs_of_pos ht] at a b ⊢
    ring_nf at a b ⊢
    try simp at a b ⊢
    linarith
  · apply no_diff _ _ hx
    intro t ht
    have a := abs_mid x t
    have b := max_mid x y t 0
    subst y
    simp [F, abs_of_pos ht] at a b ⊢
    ring_nf at a b ⊢
    try simp [abs_of_pos ht] at a b ⊢
    linarith

lemma rep_three : IsMaxPlusRep 3 F := by
  classical
  refine ⟨7,4, ![1,-1,0,0,1,-1,0], ![0,0,1,-1,-1,1,0], fun _ => 0,
    ![{0,1},{2,3},{4,5},{6,0,2}], fun _ => 1, ?_, by simp, ?_⟩
  · intro j
    fin_cases j <;> decide
  · rintro ⟨x,y⟩
    simp [F, Fin.sum_univ_succ, Finset.sup'_insert, Finset.sup'_singleton,
      abs_eq_max_neg, sub_eq_add_neg]
    ring_nf

lemma no_rep : ¬ IsMaxPlusRep 2 F := by
  classical
  rintro ⟨k,p,a,b,c,S,s,hS,hs,hg⟩
  have hp : ∀ j, ∃ i l, S j = {i,l} := by
    intro j
    have hh := (hS j).2
    have hn := Finset.card_pos.mpr (hS j).1
    have he : (S j).card = 1 ∨ (S j).card = 2 := by omega
    rcases he with he|he
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp he
      exact ⟨i,i,by simpa using hi⟩
    · obtain ⟨i,l,_,hi⟩ := Finset.card_eq_two.mp he
      exact ⟨i,l,hi⟩
  choose i l hh using hp
  have hr (x y : ℝ) : F (x,y) = ∑ j, s j * max (a (i j)*x+b (i j)*y+c (i j)) (a (l j)*x+b (l j)*y+c (l j)) := by
    rw [hg]
    apply Finset.sum_congr rfl
    intro j _
    simp [hh j, Finset.sup'_insert, Finset.sup'_singleton]
  let G (x y t : ℝ) := ∑ j, s j * max (a (i j)*x+b (i j)*y+c (i j)*t) (a (l j)*x+b (l j)*y+c (l j)*t)
  have hscale (x y t : ℝ) (ht : 0 < t) : t * F (x/t,y/t) = F (x,y) := by
    have h1 : t*(x/t)=x := by field_simp
    have h2 : t*(y/t)=y := by field_simp
    have h3 : t*(x/t-y/t)=x-y := by linarith [show t*(x/t-y/t)=t*(x/t)-t*(y/t) by ring]
    have ha (v : ℝ) : t * |v| = |t*v| := by rw [abs_mul, abs_of_nonneg ht.le]
    simp only [F, mul_add, ha, mul_max_of_nonneg _ _ ht.le, mul_zero, h1,h2,h3]
  have hG (x y t : ℝ) (ht : 0 < t) : F (x,y) = G x y t := by
    rw [← hscale x y t ht, hr, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, mul_comm t (s j), mul_assoc, mul_max_of_nonneg _ _ ht.le]
    congr 2 <;> field_simp
  have hl (x y : ℝ) : F (x,y) = G x y 0 := by
    have hc : Continuous (G x y) := by unfold G; fun_prop
    have hlim := hc.continuousAt (x := (0:ℝ))
    have ht : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (ht.mono fun t ht => hG x y t ht)) (hlim.tendsto.mono_left nhdsWithin_le_nhds)
  have odd (x y : ℝ) : F (x,y) - F (-x,-y) =
      ∑ j, s j * ((a (i j)+a (l j))*x+(b (i j)+b (l j))*y) := by
    rw [hl, hl]
    simp only [G, mul_zero, add_zero, ← Finset.sum_sub_distrib, ← mul_sub]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [show a (i j)*(-x)+b (i j)*(-y) = -(a (i j)*x+b (i j)*y) by ring,
      show a (l j)*(-x)+b (l j)*(-y) = -(a (l j)*x+b (l j)*y) by ring]
    rcases le_total (a (i j)*x+b (i j)*y) (a (l j)*x+b (l j)*y) with h|h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
  have h1 := odd 1 0
  have h2 := odd 0 1
  have h3 := odd 1 1
  norm_num [F] at h1 h2 h3
  have h4 : (∑ j, s j * (a (i j)+a (l j)+ (b (i j)+b (l j)))) =
      (∑ j, s j * (a (i j)+a (l j))) + ∑ j, s j * (b (i j)+b (l j)) := by
    simp [mul_add, Finset.sum_add_distrib]
  linarith

end OMA.P_mo_286098

open OMA.P_mo_286098

theorem OMA.solution : type_of% @OMA.S_mo_286098.main := by
  refine ⟨⟨by unfold F; fun_prop, ?_, ?_⟩, rep_three, no_rep⟩
  · intro e₁ e₂ e₃ h₁ h₂ h₃
    rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl <;> rcases h₃ with rfl|rfl
    all_goals first
      | refine ⟨3,0,0,?_⟩; intro x y hx hy hz; unfold F; dsimp at *; simp at *; grind
      | refine ⟨0,3,0,?_⟩; intro x y hx hy hz; unfold F; dsimp at *; simp at *; grind
      | refine ⟨3,-2,0,?_⟩; intro x y hx hy hz; unfold F; dsimp at *; simp at *; grind
      | refine ⟨-2,3,0,?_⟩; intro x y hx hy hz; unfold F; dsimp at *; simp at *; grind
      | refine ⟨-2,0,0,?_⟩; intro x y hx hy hz; unfold F; dsimp at *; simp at *; grind
      | refine ⟨0,-2,0,?_⟩; intro x y hx hy hz; unfold F; dsimp at *; simp at *; grind
  · intro p _ hp
    exact nd p hp

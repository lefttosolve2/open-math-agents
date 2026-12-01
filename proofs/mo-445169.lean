import OMAStatements.S_mo_445169
import Mathlib

open OMA.S_mo_445169

namespace OMA.MO445169

private theorem pd_split (p q : Plane) : pd p q = |p.1-q.1| * |p.2-q.2| := abs_mul _ _

private theorem pd_zero (p q : Plane) : pd p q = 0 ↔ p.1 = q.1 ∨ p.2 = q.2 := by
  simp [pd, mul_eq_zero, sub_eq_zero]

private theorem pc_zero {f : Plane → Plane} (hf : PCont f) {p q : Plane}
    (hp : pd p q = 0) : pd (f p) (f q) = 0 := by
  by_contra hn
  have hp' : 0 < pd (f p) (f q) := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn)
  obtain ⟨δ, hd, H⟩ := hf p _ hp'
  exact (lt_irrefl _) (H q (hp ▸ hd))

private theorem adj {f : Plane ≃ Plane} (hf : PCont f) (hi : PCont f.symm) (p q : Plane) :
    ((f p).1 = (f q).1 ∨ (f p).2 = (f q).2) ↔ (p.1 = q.1 ∨ p.2 = q.2) := by
  rw [← pd_zero, ← pd_zero]
  constructor
  · intro H
    simpa using pc_zero hi H
  · exact pc_zero hf

private def swap : Plane ≃ Plane := Equiv.prodComm ℝ ℝ

private theorem pc_swap : PCont swap := by
  intro p ε he
  refine ⟨ε, he, ?_⟩
  intro q H
  simpa [swap, pd, mul_comm] using H

private theorem pc_comp {f g : Plane → Plane} (hf : PCont f) (hg : PCont g) :
    PCont (g ∘ f) := by
  intro p ε he
  obtain ⟨δ, hd, H⟩ := hg (f p) ε he
  obtain ⟨r, hr, R⟩ := hf p δ hd
  exact ⟨r, hr, fun q hq => H (f q) (R q hq)⟩

private theorem swap_pair (f : Plane ≃ Plane) :
    (PCont f ∧ PCont f.symm) ↔ (PCont (f.trans swap) ∧ PCont (f.trans swap).symm) := by
  constructor
  · rintro ⟨hf, hi⟩
    exact ⟨@pc_comp f swap hf pc_swap, @pc_comp swap f.symm pc_swap hi⟩
  · rintro ⟨hf, hi⟩
    exact ⟨@pc_comp (f.trans swap) swap hf pc_swap,
      @pc_comp swap (f.trans swap).symm pc_swap hi⟩

private theorem coords (f : Plane ≃ Plane) (hf : PCont f) (hi : PCont f.symm)
    (h₁ : (f (1,0)).1 ≠ (f (0,0)).1) :
    ∃ g h : ℝ ≃ ℝ, ∀ p : Plane, f p = (g p.1, h p.2) := by
  have h₂ : (f (1,0)).2 = (f (0,0)).2 :=
    ((adj hf hi (1,0) (0,0)).2 (Or.inr rfl)).resolve_left h₁
  have A (x : ℝ) : (f (x,0)).2 = (f (0,0)).2 := by
    by_contra hn
    have a := ((adj hf hi (x,0) (0,0)).2 (Or.inr rfl)).resolve_right hn
    have b := ((adj hf hi (x,0) (1,0)).2 (Or.inr rfl)).resolve_right (fun e => hn (e.trans h₂))
    exact h₁ (b.symm.trans a)
  have B (y : ℝ) : (f (0,y)).1 = (f (0,0)).1 := by
    by_cases hy : y = 0
    · subst y; rfl
    · have H := (adj hf hi (0,y) (1,0)).1
      have K : (f (0,y)).2 ≠ (f (0,0)).2 := by
        intro e
        rcases H (Or.inr (e.trans h₂.symm)) with z | z
        · exact zero_ne_one z
        · exact hy z
      exact ((adj hf hi (0,y) (0,0)).2 (Or.inl rfl)).resolve_right K
  let g : ℝ → ℝ := fun x => (f (x,0)).1
  let h : ℝ → ℝ := fun y => (f (0,y)).2
  have E (p : Plane) : f p = (g p.1,h p.2) := by
    obtain ⟨x,y⟩ := p
    by_cases hx : x = 0
    · subst x
      exact Prod.ext (B y) rfl
    by_cases hy : y = 0
    · subst y
      exact Prod.ext rfl (A x)
    have N : ¬ ((f (x,y)).1 = (f (0,0)).1 ∨ (f (x,y)).2 = (f (0,0)).2) := by
      intro H
      exact ((adj hf hi (x,y) (0,0)).1 H).elim hx hy
    exact Prod.ext
      (((adj hf hi (x,y) (x,0)).2 (Or.inl rfl)).resolve_right (fun e => N (Or.inr (e.trans (A x)))))
      (((adj hf hi (x,y) (0,y)).2 (Or.inr rfl)).resolve_left (fun e => N (Or.inl (e.trans (B y)))))
  have G : Function.Bijective g := by
    constructor
    · intro a b hab
      apply congrArg Prod.fst (f.injective (show f (a,0) = f (b,0) from ?_))
      rw [E (a,0), E (b,0)]
      exact Prod.ext hab rfl
    · intro a
      obtain ⟨p, hp⟩ := f.surjective (a,0)
      rw [E] at hp
      exact ⟨p.1, congrArg Prod.fst hp⟩
  have H : Function.Bijective h := by
    constructor
    · intro a b hab
      apply congrArg Prod.snd (f.injective (show f (0,a) = f (0,b) from ?_))
      rw [E (0,a), E (0,b)]
      exact Prod.ext rfl hab
    · intro a
      obtain ⟨p, hp⟩ := f.surjective (0,a)
      rw [E] at hp
      exact ⟨p.2, congrArg Prod.snd hp⟩
  exact ⟨Equiv.ofBijective g G, Equiv.ofBijective h H, E⟩

private def ProdPC (g h : ℝ → ℝ) : Prop :=
  ∀ x b ε : ℝ, 0 < ε → ∃ δ > 0, ∀ u v : ℝ,
    |x-u| * |b-v| < δ → |g x-g u| * |h b-h v| < ε

private theorem pc_coords {f : Plane → Plane} {g h : ℝ → ℝ}
    (E : ∀ p : Plane, f p = (g p.1, h p.2)) : PCont f ↔ ProdPC g h := by
  constructor
  · intro H x b ε he
    obtain ⟨δ, hd, D⟩ := H (x,b) ε he
    refine ⟨δ, hd, fun u v huv => ?_⟩
    simpa only [E, pd_split] using D (u,v) (by simpa only [pd_split] using huv)
  · intro H p ε he
    obtain ⟨δ, hd, D⟩ := H p.1 p.2 ε he
    exact ⟨δ, hd, fun q hq => by simpa only [pd_split, E] using D q.1 q.2 (by simpa only [pd_split] using hq)⟩

private theorem prod_comm {g h : ℝ → ℝ} (H : ProdPC g h) : ProdPC h g := by
  intro x b ε he
  obtain ⟨δ, hd, D⟩ := H b x ε he
  exact ⟨δ, hd, fun u v huv => by simpa only [mul_comm] using D v u (by simpa only [mul_comm] using huv)⟩

private theorem continuous_left {g h : ℝ → ℝ} (H : ProdPC g h) (hh : Function.Injective h) :
    Continuous g := by
  have ha : 0 < |h 0 - h 1| := abs_pos.mpr (sub_ne_zero.mpr (fun e => zero_ne_one (hh e)))
  rw [Metric.continuous_iff]
  intro x ε he
  obtain ⟨δ, hd, D⟩ := H x 0 (ε * |h 0 - h 1|) (mul_pos he ha)
  refine ⟨δ, hd, fun u hu => ?_⟩
  rw [Real.dist_eq, abs_sub_comm (g u) (g x)]
  apply lt_of_mul_lt_mul_right _ (le_of_lt ha)
  apply D u 1
  rw [Real.dist_eq, abs_sub_comm u x] at hu
  simpa using hu

-- A minimum of the tilted displacement gives a center with a one-sided lower bound.
private theorem lower_step {h : ℝ → ℝ} (hh : Function.Injective h) (hc : Continuous h) :
    ∃ b k r : ℝ, 0 < k ∧ 0 < r ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ r → k*s ≤ |h b-h (b+s)| := by
  let k : ℝ := |h 1 - h 0| / 2
  have hk : 0 < k := div_pos (abs_pos.mpr (sub_ne_zero.mpr (fun e => one_ne_zero (hh e)))) (by norm_num)
  let F : ℝ → ℝ := fun t => |h t - h 0| - k*t
  have hF : Continuous F := (hc.sub continuous_const).abs.sub (continuous_const.mul continuous_id)
  obtain ⟨b, hb, hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMinOn
    ⟨0, by norm_num⟩ hF.continuousOn
  have hz : F b ≤ F 0 := hm (show (0:ℝ) ∈ Set.Icc 0 1 by norm_num)
  have hb' : b < 1 := by
    refine lt_of_le_of_ne hb.2 ?_
    intro e
    subst b
    simp [F] at hz
    dsimp [k] at hk hz
    linarith
  refine ⟨b,k,1-b,hk,sub_pos.mpr hb',fun s hs hs' => ?_⟩
  have hbs : b+s ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hb.1], by linarith⟩
  have hm' : F b ≤ F (b+s) := hm hbs
  have ht := abs_add_le (h (b+s)-h b) (h b-h 0)
  have he : h (b+s)-h b+(h b-h 0) = h (b+s)-h 0 := by ring
  rw [he, abs_sub_comm (h (b+s)) (h b)] at ht
  dsimp [F] at hm'
  linarith

private theorem affine_bound {g h : ℝ → ℝ} (H : ProdPC g h)
    (hg : Function.Injective g) (hh : Function.Injective h) (x : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, |g x-g u| ≤ C*(1+|x-u|) := by
  obtain ⟨b,k,r,hk,hr,L⟩ := lower_step hh (continuous_left (prod_comm H) hg)
  obtain ⟨δ, hd, D⟩ := H x b 1 zero_lt_one
  let η := min r (δ/2)
  have hη : 0 < η := lt_min hr (by positivity)
  refine ⟨1/(k*η), by positivity, fun u => ?_⟩
  let A := 1 + |x-u|
  have hA : 0 < A := by dsimp [A]; positivity
  let s := η/A
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hAs : A*s = η := mul_div_cancel₀ _ hA.ne'
  have hs' : s ≤ r := by
    have HB : 0 ≤ |x-u| * s := mul_nonneg (abs_nonneg _) hs
    have HE : η ≤ r := min_le_left _ _
    dsimp [A] at hAs
    linarith
  have hinput : |x-u| * |b-(b+s)| < δ := by
    have he : b-(b+s) = -s := by ring
    rw [he, abs_neg, abs_of_nonneg hs]
    have HE : η ≤ δ/2 := min_le_right _ _
    have HB : 0 ≤ |x-u| * s := mul_nonneg (abs_nonneg _) hs
    dsimp [A] at hAs
    linarith
  have hout := D u (b+s) hinput
  have hle := mul_le_mul_of_nonneg_left (L s hs hs') (abs_nonneg (g x-g u))
  have hlt : |g x-g u| * (k*s) < 1 := lt_of_le_of_lt hle hout
  have hmul := mul_lt_mul_of_pos_left hlt hA
  have heq : A*(|g x-g u| * (k*s)) = |g x-g u| * (k*η) := by
    calc
      _ = |g x-g u| * (k*(A*s)) := by ring
      _ = _ := by rw [hAs]
  rw [heq, mul_one] at hmul
  change |g x-g u| ≤ 1/(k*η)*A
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (mul_pos hk hη)]
  exact hmul.le

-- The inverse affine bound supplies a lower bound for large displacements.
-- Pairing these with small displacements in the other coordinate removes the additive term.
private theorem upper_bound (g h : ℝ ≃ ℝ) (H : ProdPC g h) (I : ProdPC g.symm h.symm) (x : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, |g x-g u| ≤ C*|x-u| := by
  obtain ⟨K,hK,HK⟩ := affine_bound (prod_comm I) h.symm.injective g.symm.injective (h 0)
  obtain ⟨M,hM,HM⟩ := affine_bound H g.injective h.injective x
  obtain ⟨δ,hd,D⟩ := H x 0 1 zero_lt_one
  let a := δ/(4*K)
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨max (M*(1/a+1)) (4*K/δ), lt_of_lt_of_le (by positivity : 0 < 4*K/δ) (le_max_right _ _), ?_⟩
  intro u
  let t := |x-u|
  change |g x-g u| ≤ max (M*(1/a+1)) (4*K/δ)*t
  have ht : 0 ≤ t := abs_nonneg _
  by_cases Ht : a ≤ t
  · have ht' : 1 ≤ (1/a)*t := by rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ ha, one_mul]; exact Ht
    have haux : 1+t ≤ (1/a+1)*t := by linarith
    calc
      _ ≤ M*(1+t) := HM u
      _ ≤ M*(1/a+1)*t := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left haux hM.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) ht
  · rcases ht.eq_or_lt with ht0 | ht0
    · have e : x = u := sub_eq_zero.mp (abs_eq_zero.mp ht0.symm)
      rw [← ht0, e, sub_self, abs_zero, mul_zero]
    let s := δ/(2*t)
    have hs : 0 < s := by dsimp [s]; positivity
    have hts : t*s = δ/2 := by dsimp [s]; field_simp
    have hsK : 2*K ≤ s := by
      rw [le_div_iff₀ (by positivity : 0 < 2*t)]
      have HH := (lt_div_iff₀ (by positivity : 0 < 4*K)).mp (lt_of_not_ge Ht)
      nlinarith only [HH]
    have HK' : s ≤ K*(1+|h 0-h s|) := by
      simpa [abs_of_pos hs] using HK (h s)
    have Hlow : s ≤ 2*K*|h 0-h s| := by linarith
    have HD : |g x-g u| * |h 0-h s| < 1 := by
      apply D u s
      rw [zero_sub, abs_neg, abs_of_pos hs]
      change t*s < δ
      rw [hts]
      linarith
    have Hprod := mul_le_mul_of_nonneg_left Hlow (abs_nonneg (g x-g u))
    have Hscaled := mul_lt_mul_of_pos_left HD (show 0 < 2*K by positivity)
    have Hls : |g x-g u| * s < 2*K := by nlinarith only [Hprod, Hscaled]
    have Hlast := mul_lt_mul_of_pos_left Hls ht0
    have Eq : t*(|g x-g u| * s) = |g x-g u| * (δ/2) := by rw [← hts]; ring
    rw [Eq] at Hlast
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    nlinarith only [Hlast]

private theorem radial (g h : ℝ ≃ ℝ) (H : ProdPC g h) (I : ProdPC g.symm h.symm) : Radial g := by
  intro x
  obtain ⟨C,hC,HC⟩ := upper_bound g h H I x
  obtain ⟨K,hK,HK⟩ := upper_bound g.symm h.symm I (by simpa using H) (g x)
  refine ⟨1/K,C,by positivity,hC,fun y => ⟨?_,HC y⟩⟩
  have HY : |x-y| ≤ K*|g x-g y| := by simpa using HK (g y)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hK]
  simpa only [mul_comm] using HY

private theorem prod_of_radial {g h : ℝ → ℝ} (G : Radial g) (H : Radial h) : ProdPC g h := by
  intro x b ε he
  obtain ⟨c,C,hc,hC,GC⟩ := G x
  obtain ⟨d,D,hd,hD,HD⟩ := H b
  refine ⟨ε/(C*D), by positivity, fun u v huv => ?_⟩
  have Hlt := (lt_div_iff₀ (mul_pos hC hD)).mp huv
  calc
    _ ≤ (C*|x-u|)*(D*|b-v|) := mul_le_mul (GC u).2 (HD v).2 (abs_nonneg _) (by positivity)
    _ = (|x-u| * |b-v|)*(C*D) := by ring
    _ < ε := Hlt

private theorem radial_symm (g : ℝ ≃ ℝ) (G : Radial g) : Radial g.symm := by
  intro x
  obtain ⟨c,C,hc,hC,H⟩ := G (g.symm x)
  refine ⟨1/C,1/c,by positivity,by positivity,fun y => ?_⟩
  have HY : c*|g.symm x-g.symm y| ≤ |x-y| ∧ |x-y| ≤ C*|g.symm x-g.symm y| := by
    simpa using H (g.symm y)
  constructor
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hC]
    simpa only [mul_comm] using HY.2
  · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
    simpa only [mul_comm] using HY.1

private theorem coords_symm {f : Plane ≃ Plane} {g h : ℝ ≃ ℝ}
    (E : ∀ p : Plane, f p = (g p.1,h p.2)) :
    ∀ p : Plane, f.symm p = (g.symm p.1,h.symm p.2) := by
  intro p
  apply f.injective
  rw [Equiv.apply_symm_apply, E]
  simp

private theorem norm_case {f : Plane ≃ Plane} {g h : ℝ ≃ ℝ}
    (E : ∀ p : Plane, f p = (g p.1,h p.2)) :
    (PCont f ∧ PCont f.symm) ↔ Radial g ∧ Radial h := by
  rw [pc_coords E, pc_coords (coords_symm E)]
  constructor
  · rintro ⟨H,I⟩
    exact ⟨radial g h H I, radial h g (prod_comm H) (prod_comm I)⟩
  · rintro ⟨G,H⟩
    exact ⟨prod_of_radial G H, prod_of_radial (radial_symm g G) (radial_symm h H)⟩

private theorem move_swap {f : Plane ≃ Plane} {g h : ℝ ≃ ℝ} :
    (∀ p : Plane, (f.trans swap) p = (g p.1,h p.2)) ↔
      (∀ p : Plane, f p = (h p.2,g p.1)) := by
  constructor <;> intro H p
  · exact congrArg Prod.swap (H p)
  · exact congrArg Prod.swap (H p)

end OMA.MO445169

open OMA.MO445169 in
theorem OMA.solution : type_of% @OMA.S_mo_445169.main := by
  intro f
  constructor
  · rintro ⟨hf,hi⟩
    by_cases ha : (f (1,0)).1 = (f (0,0)).1
    · have hb : (f (1,0)).2 ≠ (f (0,0)).2 := by
        intro hb
        exact one_ne_zero (congrArg Prod.fst (f.injective (Prod.ext ha hb)))
      obtain ⟨hf',hi'⟩ := (swap_pair f).mp ⟨hf,hi⟩
      obtain ⟨g,h,E⟩ := coords (f.trans swap) hf' hi' hb
      obtain ⟨G,H⟩ := (norm_case E).mp ⟨hf',hi'⟩
      exact ⟨g,h,G,H,Or.inr (move_swap.mp E)⟩
    · obtain ⟨g,h,E⟩ := coords f hf hi ha
      obtain ⟨G,H⟩ := (norm_case E).mp ⟨hf,hi⟩
      exact ⟨g,h,G,H,Or.inl E⟩
  · rintro ⟨g,h,G,H,E | E⟩
    · exact (norm_case E).mpr ⟨G,H⟩
    · exact (swap_pair f).mpr ((norm_case (move_swap.mpr E)).mpr ⟨G,H⟩)
import OMAStatements.S_mo_419171
import Mathlib

namespace OMA419171

lemma sepK (P : Set (ℝ × ℝ))
    (hpos : ∃ q ∈ P, 0 < q.1) (hneg : ∃ q ∈ P, q.1 < 0)
    (hzero : ∀ q ∈ P, q.1 = 0 → 0 ≤ q.2)
    (hcomp : ∀ q1 ∈ P, ∀ q2 ∈ P, 0 < q1.1 → q2.1 < 0 →
      0 ≤ q1.2 * (-q2.1) + q2.2 * q1.1) :
    ∃ v : ℝ, ∀ q ∈ P, 0 ≤ q.2 + v * q.1 := by
  obtain ⟨q0, hq0, hq0pos⟩ := hpos
  obtain ⟨r0, hr0, hr0neg⟩ := hneg
  let S : Set ℝ := (fun q : ℝ × ℝ => -q.2 / q.1) '' {q | q ∈ P ∧ 0 < q.1}
  have hbdd : BddAbove S := by
    refine ⟨r0.2 / (-r0.1), ?_⟩
    rintro _ ⟨q, ⟨hq, hqpos⟩, rfl⟩
    have h := hcomp q hq r0 hr0 hqpos hr0neg
    show -q.2 / q.1 ≤ r0.2 / (-r0.1)
    rw [div_le_div_iff₀ hqpos (by linarith)]
    nlinarith [h]
  have hne : S.Nonempty := ⟨_, q0, ⟨hq0, hq0pos⟩, rfl⟩
  refine ⟨sSup S, fun q hq => ?_⟩
  rcases lt_trichotomy q.1 0 with h | h | h
  · have hle : sSup S ≤ q.2 / (-q.1) := by
      apply csSup_le hne
      rintro _ ⟨q', ⟨hq', hq'pos⟩, rfl⟩
      have h' := hcomp q' hq' q hq hq'pos h
      show -q'.2 / q'.1 ≤ q.2 / (-q.1)
      rw [div_le_div_iff₀ hq'pos (by linarith)]
      nlinarith [h']
    have e : (q.2 / (-q.1)) * (-q.1) = q.2 := div_mul_cancel₀ _ (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (by linarith : (0:ℝ) ≤ -q.1)]
  · rw [h]; simpa using hzero q hq h
  · have hle : -q.2 / q.1 ≤ sSup S := le_csSup hbdd ⟨q, ⟨hq, h⟩, rfl⟩
    have e : (-q.2 / q.1) * q.1 = -q.2 := div_mul_cancel₀ _ (ne_of_gt h)
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) h.le]

lemma stepU {X : Type} [AddCommGroup X] [Module ℝ X] (A : Set X) (φ γ : X → ℝ)
    (hφ : ∀ x y : X, ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → t + s = 1 →
      φ (t • x + s • y) ≤ t * φ x + s * φ y)
    (hcomb : ∀ x ∈ A, ∀ y ∈ A, ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → t + s = 1 →
      t * γ x + s * γ y = 0 → 0 ≤ φ (t • x + s • y))
    (hpos : ∃ x ∈ A, 0 < γ x) (hneg : ∃ y ∈ A, γ y < 0) :
    ∃ v : ℝ, ∀ x ∈ A, 0 ≤ φ x + v * γ x := by
  obtain ⟨x1, hx1, hx1pos⟩ := hpos
  obtain ⟨y1, hy1, hy1neg⟩ := hneg
  have hz0 : ∀ q ∈ (fun x => (γ x, φ x)) '' A, q.1 = 0 → 0 ≤ q.2 := by
    rintro _ ⟨x, hx, rfl⟩ h0
    have h0' : γ x = 0 := h0
    have := hcomb x hx x hx 1 0 zero_le_one le_rfl (by norm_num) (by rw [h0']; ring)
    simpa using this
  have hc : ∀ q1 ∈ (fun x => (γ x, φ x)) '' A, ∀ q2 ∈ (fun x => (γ x, φ x)) '' A,
      0 < q1.1 → q2.1 < 0 → 0 ≤ q1.2 * (-q2.1) + q2.2 * q1.1 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxp hyn
    have hxp' : 0 < γ x := hxp
    have hyn' : γ y < 0 := hyn
    show 0 ≤ φ x * (-γ y) + φ y * γ x
    have hD : 0 < γ x - γ y := by linarith
    have ht : 0 ≤ -γ y / (γ x - γ y) := div_nonneg (by linarith) hD.le
    have hs : 0 ≤ γ x / (γ x - γ y) := div_nonneg hxp'.le hD.le
    have hts : -γ y / (γ x - γ y) + γ x / (γ x - γ y) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hD.ne']; ring
    have hz := hcomb x hx y hy _ _ ht hs hts (by ring)
    have h := le_trans hz (hφ x y _ _ ht hs hts)
    have e : -γ y / (γ x - γ y) * φ x + γ x / (γ x - γ y) * φ y
        = (φ x * (-γ y) + φ y * γ x) / (γ x - γ y) := by ring
    rw [e] at h
    have h2 := mul_nonneg h hD.le
    rwa [div_mul_cancel₀ _ hD.ne'] at h2
  obtain ⟨v, hv⟩ := sepK ((fun x => (γ x, φ x)) '' A)
    ⟨_, ⟨x1, hx1, rfl⟩, hx1pos⟩ ⟨_, ⟨y1, hy1, rfl⟩, hy1neg⟩ hz0 hc
  exact ⟨v, fun x hx => hv _ ⟨x, hx, rfl⟩⟩

lemma stepW {X : Type} [AddCommGroup X] [Module ℝ X] (A : Set X) (φ γ : X → ℝ)
    (hφ : ∀ x y : X, ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → t + s = 1 →
      φ (t • x + s • y) ≤ t * φ x + s * φ y)
    (hcomb : ∀ x ∈ A, ∀ y ∈ A, ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → t + s = 1 →
      t * γ x + s * γ y = 0 → 0 ≤ φ (t • x + s • y))
    (hle : ∀ x ∈ A, γ x ≤ 0 → 0 ≤ φ x)
    (hneg : ∃ y ∈ A, γ y < 0) :
    ∃ v : ℝ, 0 ≤ v ∧ ∀ x ∈ A, 0 ≤ φ x + v * γ x := by
  by_cases hpos : ∃ x ∈ A, 0 < γ x
  · obtain ⟨v, hv⟩ := stepU A φ γ hφ hcomb hpos hneg
    refine ⟨max v 0, le_max_right _ _, fun x hx => ?_⟩
    rcases le_or_gt (γ x) 0 with h | h
    · rcases le_or_gt 0 v with hv0 | hv0
      · rw [max_eq_left hv0]; exact hv x hx
      · rw [max_eq_right hv0.le]; simpa using hle x hx h
    · have h1 := hv x hx
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_max_left v 0)) h.le]
  · refine ⟨0, le_rfl, fun x hx => ?_⟩
    have h1 : γ x ≤ 0 := by
      by_contra hc
      exact hpos ⟨x, hx, lt_of_not_ge hc⟩
    simpa using hle x hx h1

end OMA419171

open OMA419171 in
theorem OMA.solution : type_of% @OMA.S_mo_419171.main := by
  intro X _ _ f g a b c d p hf hg ⟨x0, hgx0, hax0, hbx0⟩ hp
  have hα : ∀ x y : X, ∀ t s : ℝ, t + s = 1 →
      a (t • x + s • y) + c = t * (a x + c) + s * (a y + c) := by
    intro x y t s hts
    have hs : s = 1 - t := by linarith
    subst hs
    simp only [map_add, map_smul, smul_eq_mul]; ring
  have hβ : ∀ x y : X, ∀ t s : ℝ, t + s = 1 →
      b (t • x + s • y) + d = t * (b x + d) + s * (b y + d) := by
    intro x y t s hts
    have hs : s = 1 - t := by linarith
    subst hs
    simp only [map_add, map_smul, smul_eq_mul]; ring
  have hfc : ∀ x y : X, ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → t + s = 1 →
      f (t • x + s • y) ≤ t * f x + s * f y := fun x y t s ht hs hts => by
    simpa using hf.2 (Set.mem_univ x) (Set.mem_univ y) ht hs hts
  have hgc : ∀ x y : X, ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → t + s = 1 →
      g (t • x + s • y) ≤ t * g x + s * g y := fun x y t s ht hs hts => by
    simpa using hg.2 (Set.mem_univ x) (Set.mem_univ y) ht hs hts
  have hΦ : ∀ l m : ℝ, 0 ≤ l → ∀ x y : X, ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → t + s = 1 →
      f (t • x + s • y) - p + l * g (t • x + s • y) + m * (a (t • x + s • y) + c)
        ≤ t * (f x - p + l * g x + m * (a x + c))
          + s * (f y - p + l * g y + m * (a y + c)) := by
    intro l m hl x y t s ht hs hts
    have h1 := hfc x y t s ht hs hts
    have h2 := mul_le_mul_of_nonneg_left (hgc x y t s ht hs hts) hl
    rw [hα x y t s hts]
    have hs' : s = 1 - t := by linarith
    subst hs'
    nlinarith [h1, h2]
  -- first multiplier: the convex inequality, using the strict point
  obtain ⟨l, hl, hG⟩ := stepW {x : X | a x + c ≤ 0 ∧ b x + d = 0}
    (fun x => f x - p + 0 * g x + 0 * (a x + c)) g (hΦ 0 0 le_rfl)
    (by
      rintro x ⟨hxa, hxb⟩ y ⟨hya, hyb⟩ t s ht hs hts hγ
      have hgz : g (t • x + s • y) ≤ 0 := by
        have := hgc x y t s ht hs hts; linarith
      have haz : a (t • x + s • y) + c ≤ 0 := by
        rw [hα x y t s hts]; nlinarith
      have hbz : b (t • x + s • y) + d = 0 := by
        rw [hβ x y t s hts, hxb, hyb]; ring
      have := hp _ hgz haz hbz
      show 0 ≤ f (t • x + s • y) - p + 0 * g (t • x + s • y) + 0 * (a (t • x + s • y) + c)
      linarith)
    (by
      rintro x ⟨hxa, hxb⟩ hgx
      have := hp x hgx hxa hxb
      show 0 ≤ f x - p + 0 * g x + 0 * (a x + c)
      linarith)
    ⟨x0, ⟨hax0, hbx0⟩, hgx0⟩
  have hG' : ∀ x : X, a x + c ≤ 0 → b x + d = 0 → 0 ≤ f x - p + l * g x := by
    intro x hxa hxb
    have h : 0 ≤ f x - p + 0 * g x + 0 * (a x + c) + l * g x := hG x ⟨hxa, hxb⟩
    linarith
  -- second multiplier: the affine inequality
  have hB : ∃ m : ℝ, 0 ≤ m ∧ ∀ x : X, b x + d = 0 →
      0 ≤ f x - p + l * g x + m * (a x + c) := by
    by_cases hneg : ∃ y ∈ {x : X | b x + d = 0}, a y + c < 0
    · obtain ⟨m, hm, hm'⟩ := stepW {x : X | b x + d = 0}
        (fun x => f x - p + l * g x + 0 * (a x + c)) (fun x => a x + c) (hΦ l 0 hl)
        (by
          intro x hxb y hyb t s ht hs hts hγ
          have hxb' : b x + d = 0 := hxb
          have hyb' : b y + d = 0 := hyb
          have hγ' : t * (a x + c) + s * (a y + c) = 0 := hγ
          have haz : a (t • x + s • y) + c ≤ 0 := by
            rw [hα x y t s hts]; linarith
          have hbz : b (t • x + s • y) + d = 0 := by
            rw [hβ x y t s hts, hxb', hyb']; ring
          have := hG' _ haz hbz
          show 0 ≤ f (t • x + s • y) - p + l * g (t • x + s • y)
            + 0 * (a (t • x + s • y) + c)
          linarith)
        (by
          intro x hxb hxa
          have := hG' x hxa hxb
          show 0 ≤ f x - p + l * g x + 0 * (a x + c)
          linarith)
        hneg
      refine ⟨m, hm, fun x hxb => ?_⟩
      have h : 0 ≤ f x - p + l * g x + 0 * (a x + c) + m * (a x + c) := hm' x hxb
      linarith
    · refine ⟨0, le_rfl, fun x hxb => ?_⟩
      have h0 : 0 ≤ a x0 + c := by
        by_contra hc
        exact hneg ⟨x0, hbx0, lt_of_not_ge hc⟩
      have hr : b ((2 : ℝ) • x0 - x) + d = 0 := by
        simp only [map_sub, map_smul, smul_eq_mul]; linarith
      have h1 : 0 ≤ a ((2 : ℝ) • x0 - x) + c := by
        by_contra hc
        exact hneg ⟨_, hr, lt_of_not_ge hc⟩
      simp only [map_sub, map_smul, smul_eq_mul] at h1
      have := hG' x (by linarith) hxb
      linarith
  obtain ⟨m, hm, hB⟩ := hB
  -- third multiplier: the affine equality
  have hT : ∃ v : ℝ, ∀ x : X,
      0 ≤ f x - p + l * g x + m * (a x + c) + v * (b x + d) := by
    by_cases hb : ∃ u : X, b u ≠ 0
    · obtain ⟨u, hu⟩ := hb
      have hp1 : b (x0 + u) + d = b u := by rw [map_add]; linarith
      have hp2 : b (x0 - u) + d = -b u := by rw [map_sub]; linarith
      have hpos : ∃ x ∈ (Set.univ : Set X), 0 < (fun x => b x + d) x := by
        rcases lt_or_gt_of_ne hu with h | h
        · exact ⟨x0 - u, Set.mem_univ _, by show 0 < b (x0 - u) + d; linarith⟩
        · exact ⟨x0 + u, Set.mem_univ _, by show 0 < b (x0 + u) + d; linarith⟩
      have hneg : ∃ x ∈ (Set.univ : Set X), (fun x => b x + d) x < 0 := by
        rcases lt_or_gt_of_ne hu with h | h
        · exact ⟨x0 + u, Set.mem_univ _, by show b (x0 + u) + d < 0; linarith⟩
        · exact ⟨x0 - u, Set.mem_univ _, by show b (x0 - u) + d < 0; linarith⟩
      obtain ⟨v, hv⟩ := stepU (Set.univ : Set X)
        (fun x => f x - p + l * g x + m * (a x + c)) (fun x => b x + d) (hΦ l m hl)
        (by
          intro x _ y _ t s ht hs hts hγ
          have hγ' : t * (b x + d) + s * (b y + d) = 0 := hγ
          have hbz : b (t • x + s • y) + d = 0 := by
            rw [hβ x y t s hts]; exact hγ'
          exact hB _ hbz)
        hpos hneg
      exact ⟨v, fun x => hv x (Set.mem_univ x)⟩
    · have hb' : ∀ u : X, b u = 0 := by
        intro u
        by_contra hc
        exact hb ⟨u, hc⟩
      refine ⟨0, fun x => ?_⟩
      have hd : d = 0 := by have := hb' x0; linarith
      have := hB x (by rw [hb' x, hd]; ring)
      linarith
  obtain ⟨v, hT⟩ := hT
  exact ⟨l, m, v, hl, hm, fun x => by linarith [hT x]⟩

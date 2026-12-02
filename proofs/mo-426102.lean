import OMAStatements.S_mo_426102
import Mathlib

namespace W426

open OMA.S_mo_426102

def inT (x : ℝ × ℝ) : Prop := 0 ≤ x.1 ∧ x.1 ≤ 1/2 ∧ 1/2 ≤ x.2 ∧ x.2 ≤ 1

noncomputable def cP (x : ℝ × ℝ) : ℝ × ℝ := bProcess (aProcess (bProcess x))

def Reach (x : ℝ × ℝ) : Prop :=
  Relation.ReflTransGen (fun x y : ℝ × ℝ => y = aProcess x ∨ y = bProcess x) (0, 1) x

theorem reach_a {x : ℝ × ℝ} (h : Reach x) : Reach (aProcess x) :=
  Relation.ReflTransGen.tail h (Or.inl rfl)

theorem reach_b {x : ℝ × ℝ} (h : Reach x) : Reach (bProcess x) :=
  Relation.ReflTransGen.tail h (Or.inr rfl)

theorem reach_c {x : ℝ × ℝ} (h : Reach x) : Reach (cP x) :=
  reach_b (reach_a (reach_b h))

theorem a1 (x : ℝ × ℝ) : (aProcess x).1 = x.1 / (2 * (1 + x.1)) := rfl
theorem a2 (x : ℝ × ℝ) : (aProcess x).2 = 1/2 + x.2 / (2 * (1 + x.1)) := rfl

theorem c1 (x : ℝ × ℝ) : (cP x).1 = (x.1 + 1/2) / (2 * x.2 + 1) := by
  simp only [cP, aProcess, bProcess]
  have : (2 * (1 + (x.2 - 1/2)) : ℝ) = 2 * x.2 + 1 := by ring
  rw [this]; ring

theorem c2 (x : ℝ × ℝ) : (cP x).2 = (x.2 - 1/2) / (2 * x.2 + 1) + 1/2 := by
  simp only [cP, aProcess, bProcess]
  have : (2 * (1 + (x.2 - 1/2)) : ℝ) = 2 * x.2 + 1 := by ring
  rw [this]

theorem inT_a {x : ℝ × ℝ} (h : inT x) : inT (aProcess x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hp : 0 < 2 * (1 + x.1) := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [a1]; positivity
  · rw [a1, div_le_iff₀ hp]; nlinarith
  · rw [a2]; have : 0 ≤ x.2 / (2 * (1 + x.1)) := by positivity
    linarith
  · rw [a2]; have : x.2 / (2 * (1 + x.1)) ≤ 1/2 := by rw [div_le_iff₀ hp]; nlinarith
    linarith

theorem inT_b {x : ℝ × ℝ} (h : inT x) : inT (bProcess x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [inT, bProcess]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem inT_c {x : ℝ × ℝ} (h : inT x) : inT (cP x) := inT_b (inT_a (inT_b h))

theorem reach_inT {x : ℝ × ℝ} (h : Reach x) : inT x := by
  induction h with
  | refl => simp only [inT]; norm_num
  | tail _ hyz ih =>
    rcases hyz with rfl | rfl
    · exact inT_a ih
    · exact inT_b ih

theorem lin_bound (u s v t U V : ℝ) (hu : |u| ≤ U) (hv : |v| ≤ V) :
    |u * s + v * t| ≤ |s| * U + |t| * V := by
  calc |u * s + v * t| ≤ |u * s| + |v * t| := abs_add_le _ _
    _ = |u| * |s| + |v| * |t| := by rw [abs_mul, abs_mul]
    _ ≤ U * |s| + V * |t| := by gcongr
    _ = |s| * U + |t| * V := by ring

theorem lip_a {x y : ℝ × ℝ} (hx : inT x) (hy : inT y) {a b : ℝ}
    (ha : |x.1 - y.1| ≤ a) (hb : |x.2 - y.2| ≤ b) :
    |(aProcess x).1 - (aProcess y).1| ≤ a / 2 ∧
      |(aProcess x).2 - (aProcess y).2| ≤ (a + b) / 2 := by
  obtain ⟨x1, x2, x3, x4⟩ := hx
  obtain ⟨y1, y2, y3, y4⟩ := hy
  rw [a1, a1, a2, a2]
  have px : 0 < 1 + x.1 := by linarith
  have py : 0 < 1 + y.1 := by linarith
  constructor
  · have e : x.1 / (2 * (1 + x.1)) - y.1 / (2 * (1 + y.1)) =
        (1 / (2 * (1 + x.1) * (1 + y.1))) * (x.1 - y.1) + 0 * 0 := by
      field_simp; ring
    rw [e]
    have hu : |1 / (2 * (1 + x.1) * (1 + y.1))| ≤ 1/2 := by
      rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; nlinarith
    have := lin_bound _ (x.1 - y.1) 0 0 _ 0 hu (by simp)
    have h0 := abs_nonneg (x.1 - y.1)
    nlinarith
  · have e : 1/2 + x.2 / (2 * (1 + x.1)) - (1/2 + y.2 / (2 * (1 + y.1))) =
        (1 / (2 * (1 + x.1))) * (x.2 - y.2) +
          (y.2 / (2 * (1 + x.1) * (1 + y.1))) * (y.1 - x.1) := by
      field_simp; ring
    rw [e]
    have hu : |1 / (2 * (1 + x.1))| ≤ 1/2 := by
      rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; nlinarith
    have hv : |y.2 / (2 * (1 + x.1) * (1 + y.1))| ≤ 1/2 := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]; nlinarith
    have := lin_bound _ (x.2 - y.2) _ (y.1 - x.1) _ _ hu hv
    rw [abs_sub_comm y.1 x.1] at this
    have h0 := abs_nonneg (x.1 - y.1)
    have h0' := abs_nonneg (x.2 - y.2)
    nlinarith

theorem lip_c {x y : ℝ × ℝ} (hx : inT x) (hy : inT y) {a b : ℝ}
    (ha : |x.1 - y.1| ≤ a) (hb : |x.2 - y.2| ≤ b) :
    |(cP x).1 - (cP y).1| ≤ (a + b) / 2 ∧
      |(cP x).2 - (cP y).2| ≤ b / 2 := by
  obtain ⟨x1, x2, x3, x4⟩ := hx
  obtain ⟨y1, y2, y3, y4⟩ := hy
  rw [c1, c1, c2, c2]
  have px : 0 < 2 * x.2 + 1 := by linarith
  have py : 0 < 2 * y.2 + 1 := by linarith
  constructor
  · have e : (x.1 + 1/2) / (2 * x.2 + 1) - (y.1 + 1/2) / (2 * y.2 + 1) =
        (1 / (2 * x.2 + 1)) * (x.1 - y.1) +
          (2 * (y.1 + 1/2) / ((2 * x.2 + 1) * (2 * y.2 + 1))) * (y.2 - x.2) := by
      field_simp; ring
    rw [e]
    have hu : |1 / (2 * x.2 + 1)| ≤ 1/2 := by
      rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; nlinarith
    have hv : |2 * (y.1 + 1/2) / ((2 * x.2 + 1) * (2 * y.2 + 1))| ≤ 1/2 := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]; nlinarith
    have := lin_bound _ (x.1 - y.1) _ (y.2 - x.2) _ _ hu hv
    rw [abs_sub_comm y.2 x.2] at this
    have h0 := abs_nonneg (x.1 - y.1)
    have h0' := abs_nonneg (x.2 - y.2)
    nlinarith
  · have e : (x.2 - 1/2) / (2 * x.2 + 1) + 1/2 - ((y.2 - 1/2) / (2 * y.2 + 1) + 1/2) =
        (2 / ((2 * x.2 + 1) * (2 * y.2 + 1))) * (x.2 - y.2) + 0 * 0 := by
      field_simp; ring
    rw [e]
    have hu : |2 / ((2 * x.2 + 1) * (2 * y.2 + 1))| ≤ 1/2 := by
      rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; nlinarith
    have := lin_bound _ (x.2 - y.2) 0 0 _ 0 hu (by simp)
    have h0' := abs_nonneg (x.2 - y.2)
    nlinarith

def Lip (w : ℝ × ℝ → ℝ × ℝ) (c : ℝ) : Prop :=
  ∀ x y, inT x → inT y → ∀ d, |x.1 - y.1| ≤ d → |x.2 - y.2| ≤ d →
    |(w x).1 - (w y).1| ≤ c * d ∧ |(w x).2 - (w y).2| ≤ c * d

theorem lip_two (f g : ℝ × ℝ → ℝ × ℝ) (hf : f = aProcess ∨ f = cP) (hg : g = aProcess ∨ g = cP)
    (x y : ℝ × ℝ) (hx : inT x) (hy : inT y) (d : ℝ) (h1 : |x.1 - y.1| ≤ d)
    (h2 : |x.2 - y.2| ≤ d) :
    inT (f (g x)) ∧ inT (f (g y)) ∧
    |(f (g x)).1 - (f (g y)).1| ≤ 3/4 * d ∧ |(f (g x)).2 - (f (g y)).2| ≤ 3/4 * d := by
  have hd : 0 ≤ d := le_trans (abs_nonneg _) h1
  rcases hg with rfl | rfl <;> rcases hf with rfl | rfl
  · obtain ⟨e1, e2⟩ := lip_a hx hy h1 h2
    obtain ⟨f1, f2⟩ := lip_a (inT_a hx) (inT_a hy) e1 e2
    exact ⟨inT_a (inT_a hx), inT_a (inT_a hy), by linarith, by linarith⟩
  · obtain ⟨e1, e2⟩ := lip_a hx hy h1 h2
    obtain ⟨f1, f2⟩ := lip_c (inT_a hx) (inT_a hy) e1 e2
    exact ⟨inT_c (inT_a hx), inT_c (inT_a hy), by linarith, by linarith⟩
  · obtain ⟨e1, e2⟩ := lip_c hx hy h1 h2
    obtain ⟨f1, f2⟩ := lip_a (inT_c hx) (inT_c hy) e1 e2
    exact ⟨inT_a (inT_c hx), inT_a (inT_c hy), by linarith, by linarith⟩
  · obtain ⟨e1, e2⟩ := lip_c hx hy h1 h2
    obtain ⟨f1, f2⟩ := lip_c (inT_c hx) (inT_c hy) e1 e2
    exact ⟨inT_c (inT_c hx), inT_c (inT_c hy), by linarith, by linarith⟩

theorem lip_comp {w : ℝ × ℝ → ℝ × ℝ} {c : ℝ} (hw : Lip w c) (hc : 0 ≤ c)
    (f g : ℝ × ℝ → ℝ × ℝ) (hf : f = aProcess ∨ f = cP) (hg : g = aProcess ∨ g = cP) :
    Lip (fun x => w (f (g x))) (c * (3/4)) := by
  intro x y hx hy d h1 h2
  obtain ⟨i1, i2, e1, e2⟩ := lip_two f g hf hg x y hx hy d h1 h2
  obtain ⟨k1, k2⟩ := hw _ _ i1 i2 (3/4 * d) e1 e2
  constructor
  · calc _ ≤ c * (3/4 * d) := k1
      _ = c * (3/4) * d := by ring
  · calc _ ≤ c * (3/4 * d) := k2
      _ = c * (3/4) * d := by ring

theorem aP0 : aProcess ((0 : ℝ), (1 : ℝ)) = (0, 1) := by
  simp only [aProcess, Prod.mk.injEq]; norm_num

theorem aP1 : aProcess ((1/2 : ℝ), (1/2 : ℝ)) = (1/6, 2/3) := by
  simp only [aProcess, Prod.mk.injEq]; norm_num

theorem cP0 : cP ((0 : ℝ), (1 : ℝ)) = (1/6, 2/3) := by
  simp only [cP, aProcess, bProcess, Prod.mk.injEq]; norm_num

theorem cP1 : cP ((1/2 : ℝ), (1/2 : ℝ)) = (1/2, 1/2) := by
  simp only [cP, aProcess, bProcess, Prod.mk.injEq]; norm_num

theorem key (r : ℝ) (hr : 0 ≤ r) : ∀ n : ℕ, ∀ (w : ℝ × ℝ → ℝ × ℝ) (c : ℝ), 0 ≤ c →
    (∀ x, Reach x → Reach (w x)) → Lip w c →
    0 ≤ (w (0, 1)).2 - r * (w (0, 1)).1 → (w (1/2, 1/2)).2 - r * (w (1/2, 1/2)).1 ≤ 0 →
    ∃ x, Reach x ∧ x.2 - r * x.1 ≤ 0 ∧ -(x.2 - r * x.1) ≤ (1 + r) * c * (3/4)^n := by
  intro n
  induction n with
  | zero =>
    intro w c _ hR hL h0 h1
    refine ⟨w (1/2, 1/2), hR _ (Relation.ReflTransGen.single (Or.inr ?_)), h1, ?_⟩
    · simp only [bProcess, Prod.mk.injEq]; norm_num
    have i0 : inT ((0 : ℝ), (1 : ℝ)) := by simp only [inT]; norm_num
    have i1 : inT ((1/2 : ℝ), (1/2 : ℝ)) := by simp only [inT]; norm_num
    obtain ⟨k1, k2⟩ := hL _ _ i0 i1 (1/2) (by norm_num) (by norm_num)
    rw [abs_le] at k1 k2
    simp only [pow_zero, mul_one]
    nlinarith
  | succ n ih =>
    intro w c hc hR hL h0 h1
    have i0 : inT ((0 : ℝ), (1 : ℝ)) := by simp only [inT]; norm_num
    have i1 : inT ((1/2 : ℝ), (1/2 : ℝ)) := by simp only [inT]; norm_num
    have hpow : (1 + r) * (c * (3/4)) * (3/4)^n = (1 + r) * c * (3/4)^(n+1) := by ring
    have go : ∀ f g : ℝ × ℝ → ℝ × ℝ, (f = aProcess ∨ f = cP) → (g = aProcess ∨ g = cP) →
        0 ≤ (w (f (g (0, 1)))).2 - r * (w (f (g (0, 1)))).1 →
        (w (f (g (1/2, 1/2)))).2 - r * (w (f (g (1/2, 1/2)))).1 ≤ 0 →
        ∃ x, Reach x ∧ x.2 - r * x.1 ≤ 0 ∧ -(x.2 - r * x.1) ≤ (1 + r) * c * (3/4)^(n+1) := by
      intro f g hf hg e0 e1
      have hRf : ∀ x, Reach x → Reach (w (f (g x))) := by
        intro x hx
        apply hR
        have hg' : Reach (g x) := by rcases hg with rfl | rfl; exact reach_a hx; exact reach_c hx
        rcases hf with rfl | rfl; exact reach_a hg'; exact reach_c hg'
      obtain ⟨x, hx1, hx2, hx3⟩ := ih (fun x => w (f (g x))) (c * (3/4)) (by positivity) hRf
        (lip_comp hL hc f g hf hg) e0 e1
      exact ⟨x, hx1, hx2, by rw [← hpow]; exact hx3⟩
    by_cases q1 : (w (1/6/(2*(1+1/6)), 1/2 + (2/3)/(2*(1+1/6)))).2 -
        r * (w (1/6/(2*(1+1/6)), 1/2 + (2/3)/(2*(1+1/6)))).1 ≤ 0
    · apply go aProcess aProcess (Or.inl rfl) (Or.inl rfl)
      · rw [aP0, aP0]; exact h0
      · rw [aP1]; exact q1
    by_cases q2 : (w (1/6, 2/3)).2 - r * (w (1/6, 2/3)).1 ≤ 0
    · apply go aProcess cP (Or.inl rfl) (Or.inr rfl)
      · rw [cP0]; exact (not_le.mp q1).le
      · rw [cP1, aP1]; exact q2
    by_cases q3 : (w (cP (1/6, 2/3))).2 - r * (w (cP (1/6, 2/3))).1 ≤ 0
    · apply go cP aProcess (Or.inr rfl) (Or.inl rfl)
      · rw [aP0, cP0]; exact (not_le.mp q2).le
      · rw [aP1]; exact q3
    · apply go cP cP (Or.inr rfl) (Or.inr rfl)
      · rw [cP0]; exact (not_le.mp q3).le
      · rw [cP1, cP1]; exact h1

end W426

theorem OMA.solution : type_of% @OMA.S_mo_426102.main := by
  intro r hr ε hε
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (2 * (r:ℝ) * (1 + r)) by positivity)
    (show (3/4 : ℝ) < 1 by norm_num)
  have hL : W426.Lip id 1 := by
    intro x y _ _ d h1 h2
    simp only [id, one_mul]; exact ⟨h1, h2⟩
  obtain ⟨x, hx1, hx2, hx3⟩ := W426.key r hr0 n id 1 zero_le_one (fun _ h => h) hL
    (by simp) (by simp; norm_num; linarith)
  have hT := W426.reach_inT hx1
  obtain ⟨t1, t2, t3, t4⟩ := hT
  have hk : 0 < x.1 := by
    by_contra hc0
    have hc' := not_lt.mp hc0
    nlinarith
  refine ⟨x, hx1, hk.ne', ?_⟩
  have hk2 : 1 / (2 * (r:ℝ)) ≤ x.1 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [abs_lt]
  have e : x.2 / x.1 - r = (x.2 - r * x.1) / x.1 := by field_simp
  rw [e]
  constructor
  · rw [lt_div_iff₀ hk]
    have h3 : (1 + (r:ℝ)) * 1 * (3/4)^n < (1 + r) * (ε / (2 * r * (1 + r))) := by
      rw [mul_one]; gcongr
    have h4 : (1 + (r:ℝ)) * (ε / (2 * r * (1 + r))) = ε / (2 * r) := by
      field_simp
    have h5 : ε / (2 * (r:ℝ)) ≤ ε * x.1 := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (r:ℝ) * x.1 by
        rw [div_le_iff₀ (by positivity)] at hk2; linarith) hε.le
      linarith
    nlinarith
  · rw [div_lt_iff₀ hk]; nlinarith

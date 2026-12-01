import OMAStatements.S_mo_442724
import Mathlib

open OMA.S_mo_442724

lemma uG (x y : ℝ) : u (x, y) = 1 + ((y^2)^2 + (18-6*x^2)*y^2 + (x^2)^2 - 2*x^2 - 2)/4 := by
  unfold u; ring

lemma memU (p : ℝ × ℝ) : p ∈ U ↔ p.1^2 + p.2^2 < 4 ∧ u p < 1 := Iff.rfl

lemma uxf (x y : ℝ) : ux (x, y) = x^3 - x - 3*x*y^2 := by
  have h : HasDerivAt (fun t => u (t, y)) ((-(2*(2*x)) + 4*x^3 - 6*(2*x)*y^2)/4) x := by
    unfold u
    exact ((((((hasDerivAt_pow 2 x).const_mul 2).const_sub 2).add_const (18*y^2)).add
      (hasDerivAt_pow 4 x) |>.sub (((hasDerivAt_pow 2 x).const_mul 6).mul_const (y^2))
      |>.add_const (y^4)).div_const 4).congr_deriv (by norm_num <;> ring)
  exact h.deriv.trans (by ring)

lemma uyf (x y : ℝ) : uy (x, y) = 9*y - 3*x^2*y + y^3 := by
  have h : HasDerivAt (fun t => u (x, t)) ((18*(2*y) - 6*x^2*(2*y) + 4*y^3)/4) y := by
    unfold u
    exact (((((hasDerivAt_pow 2 y).const_mul 18).const_add (2 - 2*x^2)).add_const (x^4)
      |>.sub ((hasDerivAt_pow 2 y).const_mul (6*x^2))
      |>.add (hasDerivAt_pow 4 y)).div_const 4).congr_deriv (by norm_num <;> ring)
  exact h.deriv.trans (by ring)

lemma key (a s : ℝ) (hs : 0 ≤ s) (h4 : a + s < 4)
    (hg : s^2 + (18-6*a)*s + a^2 - 2*a - 2 < 0) : a^2 - 2*a - 2 < 0 := by
  by_contra h
  rw [not_lt] at h
  by_cases h3 : a ≤ 3
  · nlinarith [mul_nonneg hs (show 0 ≤ 18 - 6*a by linarith), sq_nonneg s]
  · have := mul_le_mul_of_nonpos_left (show s ≤ 4 - a by linarith) (show 18 - 6*a ≤ 0 by linarith)
    nlinarith [sq_nonneg (7*a-22), sq_nonneg s]

lemma seg (k c s r : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) (h0 : c < 0) (hs : s^2 + k*s + c < 0) :
    r^2 + k*r + c < 0 := by
  rcases eq_or_lt_of_le hr with h | h
  · rw [← h]; linarith
  have hs0 : 0 ≤ s := hr.trans hrs
  by_contra hn
  rw [not_lt] at hn
  nlinarith [mul_nonneg hs0 hn, mul_neg_of_pos_of_neg h hs,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hrs) h0.le,
    mul_nonneg (mul_nonneg hr hs0) (sub_nonneg.2 hrs)]

lemma disk (x y : ℝ) (h : x^2 + y^2 ≤ 4) (hu : u (x, y) ≤ 1) : x^2 + y^2 < 4 := by
  refine lt_of_le_of_ne h fun e => ?_
  have e' : y^2 = 4 - x^2 := by linarith
  rw [uG, e'] at hu
  nlinarith [sq_nonneg (4*x^2-13)]

lemma lower (x y : ℝ) (h : x^2 + y^2 ≤ 4) : 1/4 ≤ u (x, y) := by
  rw [uG]
  by_cases h3 : x^2 ≤ 3
  · nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.2 h3), sq_nonneg (x^2-1), sq_nonneg (y^2)]
  · nlinarith [mul_nonneg (show 0 ≤ x^2 - 3 by linarith) (show 0 ≤ 4 - x^2 - y^2 by linarith),
      sq_nonneg (7*x^2-22), sq_nonneg (y^2)]

lemma cases_crit (x y : ℝ) (h4 : x^2 + y^2 < 4) (h1 : x^3 - x - 3*x*y^2 = 0)
    (h2 : 9*y - 3*x^2*y + y^3 = 0) : y = 0 ∧ (x = 0 ∨ x^2 = 1) := by
  have a : y * (9 - 3*x^2 + y^2) = 0 := by linear_combination h2
  have b : x * (x^2 - 1 - 3*y^2) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 a with hy | hy
  · refine ⟨hy, ?_⟩
    rcases mul_eq_zero.1 b with h | h
    · exact Or.inl h
    · rw [hy] at h
      exact Or.inr (by linear_combination h)
  · exfalso
    rcases mul_eq_zero.1 b with h | h
    · rw [h] at hy
      nlinarith [sq_nonneg y]
    · linarith

theorem OMA.solution : type_of% @OMA.S_mo_442724.main := by
  have hu : Continuous u := by unfold u; fun_prop
  have hr : Continuous (fun p : ℝ × ℝ => p.1^2 + p.2^2) := by fun_prop
  have hUo : IsOpen U := (isOpen_lt hr continuous_const).inter (isOpen_lt hu continuous_const)
  have hcl : ∀ p ∈ closure U, p.1^2 + p.2^2 ≤ 4 ∧ u p ≤ 1 := fun p hp =>
    closure_minimal (t := {q : ℝ × ℝ | q.1^2 + q.2^2 ≤ 4 ∧ u q ≤ 1})
      (fun q hq => show _ ∧ _ from ⟨((memU q).1 hq).1.le, ((memU q).1 hq).2.le⟩)
      ((isClosed_le hr continuous_const).inter (isClosed_le hu continuous_const)) hp
  have hin : ∀ p ∈ closure U, p.1^2 + p.2^2 < 4 := fun p hp =>
    disk p.1 p.2 (hcl p hp).1 (hcl p hp).2
  have m0 : ((0:ℝ), (0:ℝ)) ∈ U := (memU _).2 ⟨by norm_num, by rw [uG]; norm_num⟩
  have m1 : ((1:ℝ), (0:ℝ)) ∈ U := (memU _).2 ⟨by norm_num, by rw [uG]; norm_num⟩
  have c0 : crit (0, 0) := by unfold crit; rw [uxf, uyf]; norm_num
  have c1 : crit (1, 0) := by unfold crit; rw [uxf, uyf]; norm_num
  have hcc : ∀ p ∈ closure U, crit p → p.2 = 0 ∧ (p.1 = 0 ∨ p.1^2 = 1) := fun p hp h =>
    cases_crit p.1 p.2 (hin p hp) ((uxf p.1 p.2).symm.trans h.1) ((uyf p.1 p.2).symm.trans h.2)
  refine ⟨by unfold u; fun_prop, hUo, ⟨⟨_, m0⟩, ?_⟩, ?_, ?_, ?_, ?_, ⟨c1, m1, ?_⟩,
    ⟨c0, m0, by rw [uG, uG]; norm_num⟩, ?_⟩
  · refine isPreconnected_of_forall ((0:ℝ), (0:ℝ)) ?_
    rintro ⟨a, b⟩ hp
    obtain ⟨h4, h1⟩ := (memU _).1 hp
    dsimp only at h4
    rw [uG] at h1
    have hg : (b^2)^2 + (18-6*a^2)*b^2 + (a^2)^2 - 2*a^2 - 2 < 0 := by linarith
    have h0 := key (a^2) (b^2) (sq_nonneg b) h4 hg
    refine ⟨(fun t : ℝ => (t*a, (0:ℝ))) '' Set.Icc 0 1 ∪ (fun t : ℝ => (a, t*b)) '' Set.Icc 0 1,
      ?_, Or.inl ⟨0, Set.left_mem_Icc.2 zero_le_one, by simp⟩,
      Or.inr ⟨1, Set.right_mem_Icc.2 zero_le_one, by simp⟩,
      IsPreconnected.union (a, 0) ⟨1, Set.right_mem_Icc.2 zero_le_one, by simp⟩
        ⟨0, Set.left_mem_Icc.2 zero_le_one, by simp⟩
        (isPreconnected_Icc.image _ (Continuous.continuousOn (by fun_prop)))
        (isPreconnected_Icc.image _ (Continuous.continuousOn (by fun_prop)))⟩
    rintro q (⟨t, ⟨ht0, ht1⟩, rfl⟩ | ⟨t, ⟨ht0, ht1⟩, rfl⟩)
    · have ht : t^2 ≤ 1 := by nlinarith
      have hc : (t*a)^2 ≤ a^2 := by
        rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg a) ht
      have F : ((t*a)^2)^2 - 2*(t*a)^2 - 2 < 0 := by
        by_cases h2 : (t*a)^2 ≤ 2
        · nlinarith [mul_nonneg (sq_nonneg (t*a)) (sub_nonneg.2 h2)]
        · nlinarith [mul_nonneg (sub_nonneg.2 hc) (show 0 ≤ a^2 + (t*a)^2 - 2 by linarith)]
      refine (memU _).2 ⟨?_, ?_⟩
      · show (t*a)^2 + (0:ℝ)^2 < 4
        nlinarith [sq_nonneg b]
      · show u (t*a, 0) < 1
        rw [uG]; linarith
    · have ht : t^2 ≤ 1 := by nlinarith
      have hc : (t*b)^2 ≤ b^2 := by
        rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg b) ht
      have F := seg (18-6*a^2) ((a^2)^2 - 2*a^2 - 2) (b^2) ((t*b)^2) (sq_nonneg _) hc h0
        (by linarith)
      refine (memU _).2 ⟨?_, ?_⟩
      · show a^2 + (t*b)^2 < 4
        linarith
      · show u (a, t*b) < 1
        rw [uG]; linarith
  · have hsub : U ⊆ Set.Icc ((-2:ℝ), (-2:ℝ)) (2, 2) := fun p hp => by
      have h := ((memU p).1 hp).1
      have a := abs_le.1 (abs_le_of_sq_le_sq
        (show p.1^2 ≤ 2^2 by nlinarith [sq_nonneg p.2]) zero_le_two)
      have b := abs_le.1 (abs_le_of_sq_le_sq
        (show p.2^2 ≤ 2^2 by nlinarith [sq_nonneg p.1]) zero_le_two)
      exact ⟨⟨a.1, b.1⟩, ⟨a.2, b.2⟩⟩
    exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_Icc)
  · intro p
    unfold lap
    simp only [uxf, uyf]
    have h1 : HasDerivAt (fun t : ℝ => t^3 - t - 3*t*p.2^2) (3*p.1^2 - 1 - 3*p.2^2) p.1 :=
      (((hasDerivAt_pow 3 p.1).sub (hasDerivAt_id p.1)).sub
        (((hasDerivAt_id p.1).const_mul 3).mul_const (p.2^2))).congr_deriv (by norm_num <;> ring)
    have h2 : HasDerivAt (fun t : ℝ => 9*t - 3*p.1^2*t + t^3) (9 - 3*p.1^2 + 3*p.2^2) p.2 :=
      ((((hasDerivAt_id p.2).const_mul 9).sub ((hasDerivAt_id p.2).const_mul (3*p.1^2))).add
        (hasDerivAt_pow 3 p.2)).congr_deriv (by norm_num <;> ring)
    rw [h1.deriv, h2.deriv]
    ring
  · intro p hp
    rw [hUo.frontier_eq] at hp
    obtain ⟨hc, hn⟩ := hp
    have h1 : u p = 1 :=
      le_antisymm (hcl p hc).2 (not_lt.1 fun h => hn ((memU p).2 ⟨hin p hc, h⟩))
    refine ⟨h1, fun hcr => ?_⟩
    obtain ⟨hy, hx⟩ := hcc p hc hcr
    have e := h1.symm.trans (uG p.1 p.2)
    rw [hy] at e
    rcases hx with hx | hx
    · rw [hx] at e
      norm_num at e
    · rw [hx] at e
      norm_num at e
  · intro p hp
    have l : 1/4 ≤ u p := lower p.1 p.2 (hcl p hp).1
    exact ⟨by linarith, (hcl p hp).2⟩
  · intro p hp
    have l : 1/4 ≤ u p := lower p.1 p.2 (hcl p hp).1
    have e : u (1, 0) = 1/4 := by rw [uG]; norm_num
    rw [e]; exact l
  · intro h
    have h0 : (0:ℝ) ∈ Prod.fst '' {p ∈ closure U | crit p} :=
      ⟨(0, 0), show _ ∧ _ from ⟨subset_closure m0, c0⟩, rfl⟩
    have h1 : (1:ℝ) ∈ Prod.fst '' {p ∈ closure U | crit p} :=
      ⟨(1, 0), show _ ∧ _ from ⟨subset_closure m1, c1⟩, rfl⟩
    obtain ⟨p, ⟨hp, hcr⟩, hx⟩ := (h.image Prod.fst continuous_fst.continuousOn).Icc_subset h0 h1
      (show (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
    obtain ⟨-, h2 | h2⟩ := hcc p hp hcr
    · rw [hx] at h2
      norm_num at h2
    · rw [hx] at h2
      norm_num at h2

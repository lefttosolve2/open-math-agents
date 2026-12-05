import OMAStatements.S_mo_485192
import Mathlib

open scoped BigOperators
open OMA.S_mo_485192

theorem OMA.solution : type_of% @OMA.S_mo_485192.main := by
  classical
  intro q hq hq1
  have hq0 : (q : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hq)
  have hlog : Real.log q < 0 := Real.log_neg hq hq1

  have h0 : (0 : ℤ → ℂ) ∈ U := by
    simp [U]

  have hadd : ∀ f g : ℤ → ℂ, f ∈ U → g ∈ U → f + g ∈ U := by
    intro f g hf hg a ha
    apply Summable.of_nonneg_of_le (fun k => by positivity)
      ?_ (((hf a ha).mul_left 2).add ((hg a ha).mul_left 2))
    intro k
    have hsq : ‖(f + g) k‖ ^ 2 ≤ 2 * ‖f k‖ ^ 2 + 2 * ‖g k‖ ^ 2 := by
      calc
        ‖(f + g) k‖ ^ 2 = ‖f k + g k‖ ^ 2 := by rfl
        _ ≤ (‖f k‖ + ‖g k‖) ^ 2 := by
          gcongr
          exact norm_add_le _ _
        _ ≤ 2 * ‖f k‖ ^ 2 + 2 * ‖g k‖ ^ 2 := by
          nlinarith [sq_nonneg (‖f k‖ - ‖g k‖)]
    calc
      ‖(f + g) k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)
          ≤ (2 * ‖f k‖ ^ 2 + 2 * ‖g k‖ ^ 2) *
            Real.exp (2 * a * |(k : ℝ)|) :=
        mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = 2 * (‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) +
          2 * (‖g k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) := by ring

  have hsmul : ∀ (c : ℂ) (f : ℤ → ℂ), f ∈ U → c • f ∈ U := by
    intro c f hf a ha
    change Summable (fun k : ℤ =>
      ‖c * f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|))
    simpa [norm_mul, mul_pow, mul_assoc] using
      (hf a ha).mul_left (‖c‖ ^ 2)

  have hdense : ∀ f : ℤ → ℂ, Summable (fun k : ℤ => ‖f k‖ ^ 2) →
      ∀ ε : ℝ, 0 < ε → ∃ g : ℤ → ℂ,
        g ∈ U ∧ Summable (fun k : ℤ => ‖f k - g k‖ ^ 2) ∧
        (∑' k : ℤ, ‖f k - g k‖ ^ 2) < ε ^ 2 := by
    intro f hf ε hε
    let F : ℤ → ℝ := fun k => ‖f k‖ ^ 2
    let T : ℝ := ∑' k, F k
    have hF : Summable F := by
      simpa [F] using hf
    have hhas : HasSum F T := by
      simpa [T] using hF.hasSum
    have hev : ∀ᶠ (s : Finset ℤ) in Filter.atTop,
        T - ε ^ 2 < s.sum F := by
      exact hhas (Ioi_mem_nhds (sub_lt_self T (sq_pos_of_pos hε)))
    obtain ⟨s, hs⟩ := hev.exists
    have hsupp : ∀ t : Finset ℤ,
        HasSum (fun k => if k ∈ t then F k else 0) (t.sum F) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
          simpa using (hasSum_zero : HasSum (fun _ : ℤ => (0 : ℝ)) 0)
      | @insert n t hnt ih =>
          rw [Finset.sum_insert hnt]
          have hn : HasSum (fun k : ℤ => if k = n then F n else 0) (F n) :=
            hasSum_ite_eq n (F n)
          have hsum := hn.add ih
          have hfun : (fun k : ℤ =>
                (if k = n then F n else 0) + (if k ∈ t then F k else 0)) =
              (fun k : ℤ => if k ∈ insert n t then F k else 0) := by
            funext k
            by_cases hkn : k = n
            · subst k
              simp [hnt]
            · simp [hkn]
          rw [hfun] at hsum
          simpa using hsum
    have hsub : HasSum (fun k : ℤ => F k - (if k ∈ s then F k else 0))
        (T - s.sum F) := hhas.sub (hsupp s)
    have hfun_diff : (fun k : ℤ => F k - (if k ∈ s then F k else 0)) =
        (fun k : ℤ => if k ∈ s then 0 else F k) := by
      funext k
      by_cases hks : k ∈ s <;> simp [hks]
    rw [hfun_diff] at hsub
    have hdiff : HasSum (fun k : ℤ => if k ∈ s then 0 else F k)
        (T - s.sum F) := hsub
    let g : ℤ → ℂ := fun k => if k ∈ s then f k else 0
    have hgU : g ∈ U := by
      intro a _
      apply summable_of_finite_support
      refine s.finite_toSet.subset ?_
      intro k hk
      change ‖g k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|) ≠ 0 at hk
      by_contra hks
      have hks' : k ∉ s := by simpa using hks
      simp [g, hks'] at hk
    have hfun : (fun k => ‖f k - g k‖ ^ 2) =
        (fun k => if k ∈ s then 0 else F k) := by
      funext k
      by_cases hks : k ∈ s <;> simp [g, F, hks]
    refine ⟨g, hgU, ?_, ?_⟩
    · rw [hfun]
      exact hdiff.summable
    · rw [hfun, hdiff.tsum_eq]
      linarith

  have hsemi : ∀ f : ℤ → ℂ, f ∈ U → ∀ a : ℝ, 0 < a →
      Summable (fun k : ℤ => ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) := by
    intro _ hf
    exact hf

  have hnuc : ∀ a b : ℝ, 0 < a → a < b →
      Summable (fun k : ℤ => Real.exp (-2 * (b - a) * |(k : ℝ)|)) := by
    intro a b _ hab
    have hc : 0 < b - a := by linarith
    let r : ℝ := Real.exp (-2 * (b - a))
    have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
    have hr_lt_one : r < 1 := by
      dsimp [r]
      rw [Real.exp_lt_one_iff]
      nlinarith
    have hgeom : Summable (fun n : ℕ => r ^ n) :=
      summable_geometric_of_lt_one hr_nonneg hr_lt_one
    have hpos_alt : Summable (fun n : ℕ =>
        Real.exp (-( (n : ℝ) * ((b - a) * 2)))) := by
      have hfun : (fun n : ℕ =>
          Real.exp (-( (n : ℝ) * ((b - a) * 2)))) =
          (fun n : ℕ => r ^ n) := by
        funext n
        dsimp [r]
        rw [show -((n : ℝ) * ((b - a) * 2)) =
            (n : ℝ) * (-2 * (b - a)) by ring]
        rw [Real.exp_nat_mul]
      rw [hfun]
      exact hgeom
    have hpos_goal :
        (fun n : ℕ => Real.exp (-2 * (b - a) * |((n : ℤ) : ℝ)|)) =
          (fun n : ℕ => Real.exp (-( (n : ℝ) * ((b - a) * 2)))) := by
      funext n
      have hcast : (((n : ℤ) : ℝ)) = (n : ℝ) := by simp
      rw [hcast]
      have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
      rw [abs_of_nonneg hn]
      congr 1
      ring
    have hneg_goal :
        (fun n : ℕ => Real.exp (-2 * (b - a) * |((-(n : ℤ) : ℤ) : ℝ)|)) =
          (fun n : ℕ => Real.exp (-( (n : ℝ) * ((b - a) * 2)))) := by
      funext n
      have hcast : (((-(n : ℤ) : ℤ) : ℝ)) = -(n : ℝ) := by simp
      rw [hcast]
      have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
      rw [abs_neg, abs_of_nonneg hn]
      congr 1
      ring
    apply Summable.of_nat_of_neg
    · rw [hpos_goal]
      exact hpos_alt
    · rw [hneg_goal]
      exact hpos_alt

  have hsum_add : ∀ (F : ℤ → ℝ), Summable F →
      Summable (fun k => F (k + 1)) := by
    intro F hF
    have h := (Equiv.addRight (1 : ℤ)).summable_iff.mpr hF
    simpa [Function.comp_def] using h

  have hsum_sub : ∀ (F : ℤ → ℝ), Summable F →
      Summable (fun k => F (k - 1)) := by
    intro F hF
    have h := (Equiv.addRight (-1 : ℤ)).summable_iff.mpr hF
    simpa [Function.comp_def, sub_eq_add_neg] using h

  have htsum_add : ∀ F : ℤ → ℝ,
      (∑' k, F (k + 1)) = ∑' k, F k := by
    intro F
    simpa [Function.comp_def] using (Equiv.addRight (1 : ℤ)).tsum_eq F

  have htsum_sub : ∀ F : ℤ → ℝ,
      (∑' k, F (k - 1)) = ∑' k, F k := by
    intro F
    simpa [Function.comp_def, sub_eq_add_neg] using
      (Equiv.addRight (-1 : ℤ)).tsum_eq F

  have hpoint_u : ∀ (f : ℤ → ℂ) (a : ℝ), 0 < a → ∀ k : ℤ,
      ‖u f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|) ≤
        Real.exp (2 * a) *
          (‖f (k + 1)‖ ^ 2 * Real.exp (2 * a * |((k + 1 : ℤ) : ℝ)|)) := by
    intro f a ha k
    change ‖f (k + 1)‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|) ≤ _
    have habs : |(k : ℝ)| ≤ |((k + 1 : ℤ) : ℝ)| + 1 := by
      have hh : (k : ℝ) = ((k + 1 : ℤ) : ℝ) - 1 := by
        push_cast
        ring
      calc
        |(k : ℝ)| = |((k + 1 : ℤ) : ℝ) - 1| := congrArg abs hh
        _ ≤ |((k + 1 : ℤ) : ℝ)| + |(1 : ℝ)| := abs_sub _ _
        _ = |((k + 1 : ℤ) : ℝ)| + 1 := by norm_num
    have hm := mul_le_mul_of_nonneg_left habs (show 0 ≤ 2 * a by positivity)
    have hexp : Real.exp (2 * a * |(k : ℝ)|) ≤
        Real.exp (2 * a) * Real.exp (2 * a * |((k + 1 : ℤ) : ℝ)|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      ‖f (k + 1)‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)
          ≤ ‖f (k + 1)‖ ^ 2 *
            (Real.exp (2 * a) * Real.exp (2 * a * |((k + 1 : ℤ) : ℝ)|)) :=
        mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ = Real.exp (2 * a) *
          (‖f (k + 1)‖ ^ 2 * Real.exp (2 * a * |((k + 1 : ℤ) : ℝ)|)) := by ring

  have hpoint_ui : ∀ (f : ℤ → ℂ) (a : ℝ), 0 < a → ∀ k : ℤ,
      ‖u_inv f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|) ≤
        Real.exp (2 * a) *
          (‖f (k - 1)‖ ^ 2 * Real.exp (2 * a * |((k - 1 : ℤ) : ℝ)|)) := by
    intro f a ha k
    change ‖f (k - 1)‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|) ≤ _
    have habs : |(k : ℝ)| ≤ |((k - 1 : ℤ) : ℝ)| + 1 := by
      have hh : (k : ℝ) = ((k - 1 : ℤ) : ℝ) + 1 := by
        push_cast
        ring
      calc
        |(k : ℝ)| = |((k - 1 : ℤ) : ℝ) + 1| := congrArg abs hh
        _ ≤ |((k - 1 : ℤ) : ℝ)| + |(1 : ℝ)| := by
          simpa only [Real.norm_eq_abs] using
            (norm_add_le (((k - 1 : ℤ) : ℝ)) (1 : ℝ))
        _ = |((k - 1 : ℤ) : ℝ)| + 1 := by norm_num
    have hm := mul_le_mul_of_nonneg_left habs (show 0 ≤ 2 * a by positivity)
    have hexp : Real.exp (2 * a * |(k : ℝ)|) ≤
        Real.exp (2 * a) * Real.exp (2 * a * |((k - 1 : ℤ) : ℝ)|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      ‖f (k - 1)‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)
          ≤ ‖f (k - 1)‖ ^ 2 *
            (Real.exp (2 * a) * Real.exp (2 * a * |((k - 1 : ℤ) : ℝ)|)) :=
        mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ = Real.exp (2 * a) *
          (‖f (k - 1)‖ ^ 2 * Real.exp (2 * a * |((k - 1 : ℤ) : ℝ)|)) := by ring

  have hu : ∀ f : ℤ → ℂ, f ∈ U → u f ∈ U := by
    intro f hf a ha
    have hs := hsum_add
      (fun k : ℤ => ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) (hf a ha)
    exact Summable.of_nonneg_of_le (fun k => by positivity)
      (hpoint_u f a ha) (hs.mul_left (Real.exp (2 * a)))

  have hui : ∀ f : ℤ → ℂ, f ∈ U → u_inv f ∈ U := by
    intro f hf a ha
    have hs := hsum_sub
      (fun k : ℤ => ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) (hf a ha)
    exact Summable.of_nonneg_of_le (fun k => by positivity)
      (hpoint_ui f a ha) (hs.mul_left (Real.exp (2 * a)))

  have hnorm_q : ‖(q : ℂ)‖ = q := by
    simp [abs_of_pos hq]

  have hnorm_v : ∀ k : ℤ,
      ‖(q : ℂ) ^ k‖ ^ 2 = Real.exp (2 * Real.log q * (k : ℝ)) := by
    intro k
    have hz : q ^ k = Real.exp (Real.log q * (k : ℝ)) := by
      rw [← Real.rpow_intCast q k]
      exact Real.rpow_def_of_pos hq (k : ℝ)
    calc
      ‖(q : ℂ) ^ k‖ ^ 2 = (q ^ k) ^ 2 := by rw [norm_zpow, hnorm_q]
      _ = (Real.exp (Real.log q * (k : ℝ))) ^ 2 := by rw [hz]
      _ = Real.exp (Real.log q * (k : ℝ) + Real.log q * (k : ℝ)) := by
        rw [Real.exp_add]
        ring
      _ = Real.exp (2 * Real.log q * (k : ℝ)) := by
        congr 1
        ring

  have hnorm_vi : ∀ k : ℤ,
      ‖(q : ℂ) ^ (-k)‖ ^ 2 = Real.exp (2 * Real.log q * (-(k : ℝ))) := by
    intro k
    simpa using hnorm_v (-k)

  have hlog_bound : ∀ x : ℝ, Real.log q * x ≤ (-Real.log q) * |x| := by
    intro x
    calc
      Real.log q * x ≤ |Real.log q * x| := le_abs_self _
      _ = |Real.log q| * |x| := abs_mul _ _
      _ = (-Real.log q) * |x| := by rw [abs_of_neg hlog]

  have hpoint_v : ∀ (f : ℤ → ℂ) (a : ℝ) (k : ℤ),
      ‖v q f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|) ≤
        ‖f k‖ ^ 2 * Real.exp (2 * (a + -Real.log q) * |(k : ℝ)|) := by
    intro f a k
    change ‖(q : ℂ) ^ k * f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|) ≤ _
    rw [norm_mul]
    have hexp : Real.exp (2 * Real.log q * (k : ℝ)) *
        Real.exp (2 * a * |(k : ℝ)|) ≤
        Real.exp (2 * (a + -Real.log q) * |(k : ℝ)|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [hlog_bound (k : ℝ)]
    calc
      (‖(q : ℂ) ^ k‖ * ‖f k‖) ^ 2 * Real.exp (2 * a * |(k : ℝ)|) =
          ‖f k‖ ^ 2 * (Real.exp (2 * Real.log q * (k : ℝ)) *
            Real.exp (2 * a * |(k : ℝ)|)) := by
        rw [mul_pow, hnorm_v]
        ring
      _ ≤ ‖f k‖ ^ 2 * Real.exp (2 * (a + -Real.log q) * |(k : ℝ)|) :=
        mul_le_mul_of_nonneg_left hexp (sq_nonneg _)

  have hpoint_vi : ∀ (f : ℤ → ℂ) (a : ℝ) (k : ℤ),
      ‖v_inv q f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|) ≤
        ‖f k‖ ^ 2 * Real.exp (2 * (a + -Real.log q) * |(k : ℝ)|) := by
    intro f a k
    change ‖(q : ℂ) ^ (-k) * f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|) ≤ _
    rw [norm_mul]
    have hb := hlog_bound (-(k : ℝ))
    rw [abs_neg] at hb
    have hexp : Real.exp (2 * Real.log q * (-(k : ℝ))) *
        Real.exp (2 * a * |(k : ℝ)|) ≤
        Real.exp (2 * (a + -Real.log q) * |(k : ℝ)|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      (‖(q : ℂ) ^ (-k)‖ * ‖f k‖) ^ 2 * Real.exp (2 * a * |(k : ℝ)|) =
          ‖f k‖ ^ 2 * (Real.exp (2 * Real.log q * (-(k : ℝ))) *
            Real.exp (2 * a * |(k : ℝ)|)) := by
        rw [mul_pow, hnorm_vi]
        ring
      _ ≤ ‖f k‖ ^ 2 * Real.exp (2 * (a + -Real.log q) * |(k : ℝ)|) :=
        mul_le_mul_of_nonneg_left hexp (sq_nonneg _)

  have hv : ∀ f : ℤ → ℂ, f ∈ U → v q f ∈ U := by
    intro f hf a ha
    exact Summable.of_nonneg_of_le (fun k => by positivity)
      (fun k => hpoint_v f a k) (hf (a + -Real.log q) (by linarith))

  have hvi : ∀ f : ℤ → ℂ, f ∈ U → v_inv q f ∈ U := by
    intro f hf a ha
    exact Summable.of_nonneg_of_le (fun k => by positivity)
      (fun k => hpoint_vi f a k) (hf (a + -Real.log q) (by linarith))

  have hule : ∀ f : ℤ → ℂ, f ∈ U → ∀ a : ℝ, 0 < a →
      (∑' k : ℤ, ‖u f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) ≤
        Real.exp (2 * a) *
          (∑' k : ℤ, ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) := by
    intro f hf a ha
    have hs := hsum_add
      (fun k : ℤ => ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) (hf a ha)
    calc
      (∑' k : ℤ, ‖u f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|))
          ≤ ∑' k : ℤ, Real.exp (2 * a) *
            (‖f (k + 1)‖ ^ 2 * Real.exp (2 * a * |((k + 1 : ℤ) : ℝ)|)) :=
        Summable.tsum_le_tsum (hpoint_u f a ha) ((hu f hf) a ha)
          (hs.mul_left (Real.exp (2 * a)))
      _ = Real.exp (2 * a) *
          (∑' k : ℤ, ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) := by
        rw [tsum_mul_left, htsum_add
          (fun k : ℤ => ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|))]

  have huile : ∀ f : ℤ → ℂ, f ∈ U → ∀ a : ℝ, 0 < a →
      (∑' k : ℤ, ‖u_inv f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) ≤
        Real.exp (2 * a) *
          (∑' k : ℤ, ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) := by
    intro f hf a ha
    have hs := hsum_sub
      (fun k : ℤ => ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) (hf a ha)
    calc
      (∑' k : ℤ, ‖u_inv f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|))
          ≤ ∑' k : ℤ, Real.exp (2 * a) *
            (‖f (k - 1)‖ ^ 2 * Real.exp (2 * a * |((k - 1 : ℤ) : ℝ)|)) :=
        Summable.tsum_le_tsum (hpoint_ui f a ha) ((hui f hf) a ha)
          (hs.mul_left (Real.exp (2 * a)))
      _ = Real.exp (2 * a) *
          (∑' k : ℤ, ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) := by
        rw [tsum_mul_left, htsum_sub
          (fun k : ℤ => ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|))]

  have hvle : ∀ f : ℤ → ℂ, f ∈ U → ∀ a : ℝ, 0 < a →
      (∑' k : ℤ, ‖v q f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) ≤
        (∑' k : ℤ, ‖f k‖ ^ 2 *
          Real.exp (2 * (a + -Real.log q) * |(k : ℝ)|)) := by
    intro f hf a ha
    exact Summable.tsum_le_tsum (fun k => hpoint_v f a k) ((hv f hf) a ha)
      (hf (a + -Real.log q) (by linarith))

  have hvile : ∀ f : ℤ → ℂ, f ∈ U → ∀ a : ℝ, 0 < a →
      (∑' k : ℤ, ‖v_inv q f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) ≤
        (∑' k : ℤ, ‖f k‖ ^ 2 *
          Real.exp (2 * (a + -Real.log q) * |(k : ℝ)|)) := by
    intro f hf a ha
    exact Summable.tsum_le_tsum (fun k => hpoint_vi f a k) ((hvi f hf) a ha)
      (hf (a + -Real.log q) (by linarith))

  have hrel : ∀ f : ℤ → ℂ, f ∈ U →
      u (v q f) = fun k => (q : ℂ) * v q (u f) k := by
    intro f _
    funext k
    change (q : ℂ) ^ (k + 1) * f (k + 1) =
      (q : ℂ) * ((q : ℂ) ^ k * f (k + 1))
    rw [zpow_add_one₀ hq0]
    ring

  exact ⟨h0, hadd, hsmul, hdense, hsemi, hnuc, hu, hui, hv, hvi,
    hule, huile, hvle, hvile, hrel⟩

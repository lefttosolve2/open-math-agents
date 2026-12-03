import OMAStatements.S_mo_235072
import Mathlib

namespace OMA.P235072
open OMA.S_mo_235072

def LF (u : Frac) : Frac := (u.1, u.1 + u.2)
def LTr (u : Frac) : Frac := (u.2, 2 * u.2 - u.1)

lemma descend_LF (w : List Bool) : ∀ u v : Frac,
    descend w (LF u) (LF v) = LF (descend w u v) := by
  induction w with
  | nil => intro u v; simp only [descend, mediant, LF]; ext <;> simp <;> ring
  | cons b w ih =>
    intro u v
    cases b
    · simp only [descend]
      rw [show mediant (LF u) (LF v) = LF (mediant u v) by
        simp only [mediant, LF]; ext <;> simp; ring]
      exact ih _ _
    · simp only [descend]
      rw [show mediant (LF u) (LF v) = LF (mediant u v) by
        simp only [mediant, LF]; ext <;> simp; ring]
      exact ih _ _

lemma descend_LT (w : List Bool) : ∀ u v : Frac,
    descend w (LTr u) (LTr v) = LTr (descend w u v) := by
  induction w with
  | nil => intro u v; simp only [descend, mediant, LTr]; ext <;> simp <;> ring
  | cons b w ih =>
    intro u v
    cases b
    · simp only [descend]
      rw [show mediant (LTr u) (LTr v) = LTr (mediant u v) by
        simp only [mediant, LTr]; ext <;> simp; ring]
      exact ih _ _
    · simp only [descend]
      rw [show mediant (LTr u) (LTr v) = LTr (mediant u v) by
        simp only [mediant, LTr]; ext <;> simp; ring]
      exact ih _ _

lemma descend_pos (w : List Bool) : ∀ u v : Frac, 0 ≤ u.1 → 0 < u.2 → 0 ≤ v.1 → 0 < v.2 →
    0 ≤ (descend w u v).1 ∧ 0 < (descend w u v).2 := by
  induction w with
  | nil => intro u v h1 h2 h3 h4; simp only [descend, mediant]; constructor <;> omega
  | cons b w ih =>
    intro u v h1 h2 h3 h4
    cases b
    · simp only [descend]; apply ih <;> (try simp only [mediant]) <;> omega
    · simp only [descend]; apply ih <;> (try simp only [mediant]) <;> omega

lemma dyadic_bounds (w : List Bool) : 0 < dyadic w ∧ dyadic w < 1 := by
  induction w with
  | nil => simp only [dyadic]; norm_num
  | cons b w ih =>
    cases b
    · simp only [dyadic]; constructor <;> linarith [ih.1, ih.2]
    · simp only [dyadic]; constructor <;> linarith [ih.1, ih.2]

lemma dyadic_inj : ∀ w₁ w₂ : List Bool, dyadic w₁ = dyadic w₂ → w₁ = w₂ := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ h
    cases w₂ with
    | nil => rfl
    | cons b w =>
      have := dyadic_bounds w
      cases b <;> simp only [dyadic] at h <;> linarith [this.1, this.2]
  | cons b w ih =>
    intro w₂ h
    have hb := dyadic_bounds w
    cases w₂ with
    | nil => cases b <;> simp only [dyadic] at h <;> linarith [hb.1, hb.2]
    | cons c w' =>
      have hc := dyadic_bounds w'
      cases b <;> cases c <;> simp only [dyadic] at h
      · rw [ih w' (by linarith)]
      · linarith [hb.1, hb.2, hc.1, hc.2]
      · linarith [hb.1, hb.2, hc.1, hc.2]
      · rw [ih w' (by linarith)]

lemma dyadic_surj : ∀ n k : ℕ, k < 2^n → ∃ w, dyadic w = ((2*k+1 : ℕ) : ℚ) / 2^(n+1) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by simpa using hk
    subst this
    exact ⟨[], by simp [dyadic]⟩
  | succ n ih =>
    intro k hk
    by_cases h : k < 2^n
    · obtain ⟨w, hw⟩ := ih k h
      refine ⟨false :: w, ?_⟩
      simp only [dyadic, hw]
      rw [pow_succ (2:ℚ) (n+1)]
      field_simp
    · obtain ⟨w, hw⟩ := ih (k - 2^n) (by rw [pow_succ] at hk; omega)
      refine ⟨true :: w, ?_⟩
      simp only [dyadic, hw]
      have hk' : k = (k - 2^n) + 2^n := by omega
      rw [hk']
      push_cast
      rw [Nat.sub_add_cancel (by omega)]
      rw [pow_succ (2:ℚ) (n+1), pow_succ (2:ℚ) n]
      field_simp
      ring

end OMA.P235072

open OMA.S_mo_235072 OMA.P235072 in
theorem OMA.solution : type_of% @OMA.S_mo_235072.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [box, descend, mediant, value]
  · intro w
    have hd : descend (false :: w) (0,1) (1,1) = LF (descend w (0,1) (1,1)) := by
      simp only [descend]
      rw [← descend_LF]; rfl
    obtain ⟨h1, h2⟩ := descend_pos w (0,1) (1,1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    unfold box
    rw [hd]
    simp only [value, LF]
    set p := (descend w (0,1) (1,1)).1
    set q := (descend w (0,1) (1,1)).2
    have hq : (q:ℚ) ≠ 0 := by exact_mod_cast h2.ne'
    have hpq : (p:ℚ) + q ≠ 0 := by
      have : (0:ℚ) < p + q := by exact_mod_cast (by omega : (0:ℤ) < p + q)
      exact this.ne'
    push_cast
    field_simp
    ring
  · intro w
    have hd : descend (true :: w) (0,1) (1,1) = LTr (descend w (0,1) (1,1)) := by
      simp only [descend]
      rw [← descend_LT]; rfl
    obtain ⟨h1, h2⟩ := descend_pos w (0,1) (1,1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    unfold box
    rw [hd]
    simp only [value, LTr]
    set p := (descend w (0,1) (1,1)).1
    set q := (descend w (0,1) (1,1)).2
    have hq : (q:ℚ) ≠ 0 := by exact_mod_cast h2.ne'
    push_cast
    rw [show (2:ℚ) - p / q = (2 * q - p) / q by field_simp]
    rw [one_div_div]
  · exact fun a b h => dyadic_inj a b h
  · exact dyadic_surj

import OMAStatements.S_mo_37266
import Mathlib

namespace OMA.P37266
open OMA.S_mo_37266

theorem val_mix (q : Plane) (x A : Pt) (t : ℝ) :
    val q (mix x A t) = (1 - t) * val q x + t * val q A := by
  simp only [val, mix]; ring

theorem tau_spec (u w : ℝ) (hu : 0 ≤ u) (hw : 0 < w) :
    0 ≤ u / (u + w) ∧ u / (u + w) ≤ 1 ∧ u / (u + w) * (u + w) = u := by
  have hpos : 0 < u + w := by linarith
  refine ⟨div_nonneg hu hpos.le, (div_le_one hpos).2 (by linarith), ?_⟩
  field_simp

theorem key (f : Pt → ℝ) (s : Finset Plane) (hle : ∀ p ∈ s, ∀ x, val p x ≤ f x)
    (hsk : ∀ x, skeleton s x → represented f s x) (x A : Pt) (p : Plane) (hp : p ∈ s)
    (hmax : ∀ q ∈ s, val q x ≤ val p x) (hA : skeleton s A) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ f (mix x A t) = val p (mix x A t) := by
  classical
  by_cases h : ∀ q ∈ s, val q A ≤ val p A
  · refine ⟨1, zero_le_one, le_refl _, ?_⟩
    have hm : mix x A 1 = A := by simp [mix]
    rw [hm]
    obtain ⟨p', hp', e⟩ := hsk A hA
    exact le_antisymm (by rw [e]; exact h p' hp') (hle p hp A)
  · push Not at h
    obtain ⟨q1, hq1, hq1A⟩ := h
    have hne : (s.filter (fun q => val p A < val q A)).Nonempty :=
      ⟨q1, Finset.mem_filter.2 ⟨hq1, hq1A⟩⟩
    obtain ⟨q0, hq0, hmin⟩ := Finset.exists_min_image _
      (fun q => (val p x - val q x) / ((val p x - val q x) + (val q A - val p A))) hne
    rw [Finset.mem_filter] at hq0
    obtain ⟨hq0s, hq0A⟩ := hq0
    obtain ⟨t0, t1, t2⟩ := tau_spec (val p x - val q0 x) (val q0 A - val p A)
      (sub_nonneg.2 (hmax q0 hq0s)) (sub_pos.2 hq0A)
    obtain ⟨τ, hτ⟩ : ∃ τ : ℝ,
        τ = (val p x - val q0 x) / ((val p x - val q0 x) + (val q0 A - val p A)) := ⟨_, rfl⟩
    have hmin' : ∀ q ∈ s, val p A < val q A →
        τ ≤ (val p x - val q x) / ((val p x - val q x) + (val q A - val p A)) := by
      intro q hq hlt
      rw [hτ]
      exact hmin q (Finset.mem_filter.2 ⟨hq, hlt⟩)
    rw [← hτ] at t0 t1 t2
    refine ⟨τ, t0, t1, ?_⟩
    have hy : skeleton s (mix x A τ) := by
      refine Or.inr (Or.inr ⟨p, hp, q0, hq0s, ?_, ?_⟩)
      · rintro rfl
        exact lt_irrefl _ hq0A
      · rw [val_mix, val_mix]
        linarith
    obtain ⟨p', hp', e⟩ := hsk _ hy
    refine le_antisymm ?_ (hle p hp _)
    rw [e, val_mix, val_mix]
    have hx' := hmax p' hp'
    by_cases hc : val p A < val p' A
    · obtain ⟨_, _, s2⟩ := tau_spec (val p x - val p' x) (val p' A - val p A)
        (sub_nonneg.2 hx') (sub_pos.2 hc)
      have hm := hmin' p' hp' hc
      have h4 := mul_le_mul_of_nonneg_right hm
        (by linarith : (0:ℝ) ≤ (val p x - val p' x) + (val p' A - val p A))
      rw [s2] at h4
      linarith
    · have hc' := not_lt.1 hc
      linarith [mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 hx'), mul_nonneg t0 (sub_nonneg.2 hc')]

theorem part1 (f : Pt → ℝ) (s : Finset Plane) (hs : s.Nonempty) (hsup : hasSupport f)
    (hle : ∀ p ∈ s, ∀ x, val p x ≤ f x)
    (hsk : ∀ x, skeleton s x → represented f s x) (x : Pt) : represented f s x := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image s (fun q => val q x) hs
  obtain ⟨t, ht0, ht1, hA⟩ := key f s hle hsk x (2 * x.1, 0) p hp hmax (Or.inr (Or.inl rfl))
  obtain ⟨u, hu0, hu1, hB⟩ := key f s hle hsk x (0, 2 * x.2) p hp hmax (Or.inl rfl)
  obtain ⟨P, hPx, hPle⟩ := hsup x
  refine ⟨p, hp, le_antisymm ?_ (hle p hp x)⟩
  have h1 := hPle (mix x (2 * x.1, 0) t)
  have h2 := hPle (mix x (0, 2 * x.2) u)
  rw [hA, val_mix, val_mix] at h1
  rw [hB, val_mix, val_mix] at h2
  rw [← hPx]
  have mP : val P (2 * x.1, 0) + val P (0, 2 * x.2) = 2 * val P x := by
    simp only [val]; ring
  have mp : val p (2 * x.1, 0) + val p (0, 2 * x.2) = 2 * val p x := by
    simp only [val]; ring
  rcases eq_or_lt_of_le ht0 with ht | ht
  · rw [← ht] at h1
    linarith
  · have e1 := mul_le_mul_of_nonneg_left h1 hu0
    have e2 := mul_le_mul_of_nonneg_left h2 ht0
    have mP' : t * u * (val P (2 * x.1, 0) + val P (0, 2 * x.2)) = t * u * (2 * val P x) := by
      rw [mP]
    have mp' : t * u * (val p (2 * x.1, 0) + val p (0, 2 * x.2)) = t * u * (2 * val p x) := by
      rw [mp]
    have e3 : (t + u) * val P x ≤ (t + u) * val p x := by linarith
    exact le_of_mul_le_mul_left e3 (by linarith)

theorem part2 (f : Pt → ℝ) (x : Pt) (h k : ℝ) (hh : 0 < h) (hk : 0 < k)
    (hX : flatX f x h) (hY : flatY f (sx x h) k) (p : Plane)
    (hp : touches f p (sy (sx x h) k)) :
    touches f p x ∧ ∀ q, touches f q (sy (sx x h) k) → p = q := by
  have gen : ∀ q : Plane, touches f q (sy (sx x h) k) →
      val q x = f x ∧ val q (sx x h) = f (sx x h) := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := hq
    unfold flatX at hX
    unfold flatY at hY
    have a1 := hq2 (sx x h)
    have a2 := hq2 (sy (sx x h) (2 * k))
    have a3 := hq2 x
    have a4 := hq2 (sx x (2 * h))
    have m1 : 2 * val q (sy (sx x h) k) = val q (sx x h) + val q (sy (sx x h) (2 * k)) := by
      simp only [val, sx, sy]; ring
    have m2 : 2 * val q (sx x h) = val q x + val q (sx x (2 * h)) := by
      simp only [val, sx]; ring
    have b1 : val q (sx x h) = f (sx x h) := by linarith
    exact ⟨by linarith, b1⟩
  obtain ⟨g1, g2⟩ := gen p hp
  refine ⟨⟨g1, hp.2⟩, ?_⟩
  intro q hq
  obtain ⟨g3, g4⟩ := gen q hq
  have e1 : val p x = val q x := by rw [g1, g3]
  have e2 : val p (sx x h) = val q (sx x h) := by rw [g2, g4]
  have e3 : val p (sy (sx x h) k) = val q (sy (sx x h) k) := by rw [hp.1, hq.1]
  simp only [val, sx, sy] at e1 e2 e3
  have ha : p.a = q.a := by
    have h0 : (p.a - q.a) * h = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h1 | h1
    · linarith
    · exact absurd h1 hh.ne'
  have hb : p.b = q.b := by
    have h0 : (p.b - q.b) * k = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h1 | h1
    · linarith
    · exact absurd h1 hk.ne'
  have hc : p.c = q.c := by
    rw [ha, hb] at e1
    linarith
  cases p
  cases q
  simp only [Plane.mk.injEq]
  exact ⟨ha, hb, hc⟩

end OMA.P37266

theorem OMA.solution : type_of% @OMA.S_mo_37266.main := by
  refine ⟨?_, ?_⟩
  · intro f s hs hsup hle hsk x
    exact OMA.P37266.part1 f s hs hsup hle hsk x
  · intro f x h k hh hk hX hY p hp
    exact OMA.P37266.part2 f x h k hh hk hX hY p hp

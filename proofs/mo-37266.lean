import OMAStatements.S_mo_37266
import Mathlib

namespace OMA.P37266

open OMA.S_mo_37266

theorem endpoint (f : Pt → ℝ) (s : Finset Plane) (x v : Pt) (r : Plane) (hr : r ∈ s)
    (hle : ∀ p ∈ s, ∀ y, val p y ≤ f y) (hskel : ∀ y, skeleton s y → represented f s y)
    (hstrict : ∀ q ∈ s, q ≠ r → val q x < val r x) (hend : skeleton s (x + v)) :
    ∃ t : ℝ, 0 < t ∧ f (x + t • v) = val r (x + t • v) := by
  obtain ⟨m, hm⟩ : ∃ m : Plane → ℝ, ∀ q, m q = (r.a - q.a) * v.1 + (r.b - q.b) * v.2 :=
    ⟨_, fun q => rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Plane → ℝ, ∀ q, φ q = val r x - val q x := ⟨_, fun q => rfl⟩
  have hval : ∀ q t, val r (x + t • v) - val q (x + t • v) = φ q + t * m q := by
    intro q t
    rw [hφ, hm]
    simp only [val, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hmr : m r = 0 := by rw [hm]; ring
  have hφnn : ∀ q ∈ s, 0 ≤ φ q := by
    intro q hq
    by_cases hqr : q = r
    · subst hqr; rw [hφ]; simp
    · have := hstrict q hq hqr; rw [hφ]; linarith
  have hφpos : ∀ q ∈ s, q ≠ r → 0 < φ q := by
    intro q hq hqr
    have := hstrict q hq hqr; rw [hφ]; linarith
  obtain ⟨τ, hτ⟩ : ∃ τ : Plane → ℝ, ∀ q, τ q = if m q < 0 then -φ q / m q else 1 :=
    ⟨_, fun q => rfl⟩
  have hτpos : ∀ q ∈ s, 0 < τ q := by
    intro q hq
    rw [hτ]
    split_ifs with hmq
    · have hqr : q ≠ r := by rintro rfl; rw [hmr] at hmq; exact lt_irrefl _ hmq
      exact div_pos_of_neg_of_neg (by linarith [hφpos q hq hqr]) hmq
    · exact one_pos
  obtain ⟨q0, hq0, hmin⟩ := s.exists_min_image τ ⟨r, hr⟩
  set t1 := min 1 (τ q0) with ht1def
  have ht1 : 0 < t1 := lt_min one_pos (hτpos q0 hq0)
  have hge : ∀ q ∈ s, val q (x + t1 • v) ≤ val r (x + t1 • v) := by
    intro q hq
    have h := hval q t1
    by_cases hmq : m q < 0
    · have hτq : τ q = -φ q / m q := by rw [hτ, if_pos hmq]
      have h1 : t1 ≤ -φ q / m q := (min_le_right _ _).trans (hτq ▸ hmin q hq)
      have h2 : (-φ q / m q) * m q ≤ t1 * m q := mul_le_mul_of_nonpos_right h1 hmq.le
      rw [div_mul_cancel₀ _ hmq.ne] at h2
      linarith
    · push Not at hmq
      have := hφnn q hq
      have := mul_nonneg ht1.le hmq
      linarith
  have hsk : skeleton s (x + t1 • v) := by
    by_cases h1 : 1 ≤ τ q0
    · have : t1 = 1 := min_eq_left h1
      rw [this, one_smul]
      exact hend
    · push Not at h1
      have hmq : m q0 < 0 := by
        by_contra hmq
        rw [hτ, if_neg hmq] at h1
        exact lt_irrefl _ h1
      have ht : t1 = -φ q0 / m q0 := by
        rw [ht1def, min_eq_right h1.le, hτ, if_pos hmq]
      have hqr : q0 ≠ r := by rintro rfl; rw [hmr] at hmq; exact lt_irrefl _ hmq
      right; right
      refine ⟨r, hr, q0, hq0, fun h => hqr h.symm, ?_⟩
      have h := hval q0 t1
      rw [ht, div_mul_cancel₀ _ hmq.ne] at h
      rw [← ht] at h
      linarith
  obtain ⟨p, hp, hfp⟩ := hskel _ hsk
  refine ⟨t1, ht1, le_antisymm ?_ (hle r hr _)⟩
  rw [hfp]
  exact hge p hp

end OMA.P37266

open OMA.S_mo_37266 OMA.P37266 in
theorem OMA.solution : type_of% @OMA.S_mo_37266.main := by
  constructor
  · intro f s hs hsup hle hskel x
    by_cases hx : skeleton s x
    · exact hskel x hx
    obtain ⟨r, hr, hrmax⟩ := s.exists_max_image (fun p => val p x) hs
    have hstrict : ∀ q ∈ s, q ≠ r → val q x < val r x := by
      intro q hq hqr
      refine lt_of_le_of_ne (hrmax q hq) fun heq => hx ?_
      right; right
      exact ⟨q, hq, r, hr, hqr, heq⟩
    let v : Pt := (x.1, -x.2)
    have hA : skeleton s (x + v) := Or.inr (Or.inl (by simp [v]))
    have hB : skeleton s (x + -v) := Or.inl (by simp [v])
    obtain ⟨t1, ht1, ha⟩ := endpoint f s x v r hr hle hskel hstrict hA
    obtain ⟨t2, ht2, hb⟩ := endpoint f s x (-v) r hr hle hskel hstrict hB
    obtain ⟨P, hPx, hPle⟩ := hsup x
    refine ⟨r, hr, le_antisymm ?_ (hle r hr x)⟩
    have e1 : ∀ q : Plane, (t1 + t2) * val q x =
        t2 * val q (x + t1 • v) + t1 * val q (x + t2 • -v) := by
      intro q
      simp only [val, v, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_neg, Prod.snd_neg]
      ring
    have h1 := hPle (x + t1 • v)
    have h2 := hPle (x + t2 • -v)
    have key : (t1 + t2) * val P x ≤ (t1 + t2) * val r x := by
      rw [e1 P, e1 r, ← ha, ← hb]
      nlinarith [mul_le_mul_of_nonneg_left h1 ht2.le, mul_le_mul_of_nonneg_left h2 ht1.le]
    rw [← hPx]
    exact le_of_mul_le_mul_left key (by linarith)
  · intro f x h k hh hk hfx hfy p hp
    unfold flatX at hfx
    unfold flatY at hfy
    have midx : ∀ q : Plane, 2 * val q (sx x h) = val q x + val q (sx x (2 * h)) := by
      intro q; simp only [val, sx]; ring
    have midy : ∀ q : Plane, 2 * val q (sy (sx x h) k) =
        val q (sx x h) + val q (sy (sx x h) (2 * k)) := by
      intro q; simp only [val, sx, sy]; ring
    have touch : ∀ q, touches f q (sy (sx x h) k) → val q x = f x ∧
        val q (sx x (2 * h)) = f (sx x (2 * h)) ∧
        val q (sy (sx x h) (2 * k)) = f (sy (sx x h) (2 * k)) := by
      intro q hq
      have h1 := hq.2 (sx x h)
      have h2 := hq.2 (sy (sx x h) (2 * k))
      have h3 := hq.2 x
      have h4 := hq.2 (sx x (2 * h))
      have h5 := hq.1
      have m1 := midx q
      have m2 := midy q
      refine ⟨by linarith, by linarith, by linarith⟩
    refine ⟨⟨(touch p hp).1, hp.2⟩, fun q hq => ?_⟩
    obtain ⟨a1, a2, a3⟩ := touch p hp
    obtain ⟨b1, b2, b3⟩ := touch q hq
    have e1 : val p x = val q x := by rw [a1, b1]
    have e2 : val p (sx x (2 * h)) = val q (sx x (2 * h)) := by rw [a2, b2]
    have e3 : val p (sy (sx x h) (2 * k)) = val q (sy (sx x h) (2 * k)) := by rw [a3, b3]
    obtain ⟨pa, pb, pc⟩ := p
    obtain ⟨qa, qb, qc⟩ := q
    simp only [val, sx, sy] at e1 e2 e3
    have ha : pa = qa := by
      have : (pa - qa) * (2 * h) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · linarith
    subst ha
    have hb : pb = qb := by
      have : (pb - qb) * (2 * k) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · linarith
    subst hb
    have hc : pc = qc := by linarith
    subst hc
    rfl

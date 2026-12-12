import OMAStatements.S_mo_327313
import Mathlib

/-!
A pants decomposition is built by numbering the cuff slots `s = 3 p + i` and gluing slots
`2 k` and `2 k + 1` along curve `k`. The intersection numbers at indices `3 k`, `3 k + 1`,
`3 k + 2` are `m k`, `c |t k| + R` and `c |t k - m k| + R` with `c > 0`, which determine
`m k` and then `t k` (using twist nonnegativity when `m k = 0`). Equivariance is a direct
unfolding. Non-injectivity: `m = 0` with `t = 0` or `t = 1`, and `m = 2` with `t = 1` or `-1`.
-/

open OMA.S_mo_327313 in
theorem OMA.solution : type_of% @OMA.S_mo_327313.main := by
  have F0 : ∀ (g : ℕ) (P : PantsDecomp g) (z : DTCurve P) (idx : Fin (9 * g - 9))
      (k : Fin (3 * g - 3)), idx.1 = 3 * k.1 → dtIntersect P z idx = z.m k := by
    intro g P z idx k h
    have h1 : idx.1 % 3 = 0 := by omega
    have h2 : (⟨idx.1 / 3, by have := idx.2; omega⟩ : Fin (3 * g - 3)) = k :=
      Fin.ext (by show idx.1 / 3 = k.1; omega)
    simp only [dtIntersect, h1, h2]
  have F1 : ∀ (g : ℕ) (P : PantsDecomp g) (z : DTCurve P) (idx : Fin (9 * g - 9))
      (k : Fin (3 * g - 3)), idx.1 = 3 * k.1 + 1 →
      dtIntersect P z idx = dualCoeff P k * (z.t k).natAbs + returnOffset P z.m k := by
    intro g P z idx k h
    have h1 : idx.1 % 3 = 1 := by omega
    have h2 : (⟨idx.1 / 3, by have := idx.2; omega⟩ : Fin (3 * g - 3)) = k :=
      Fin.ext (by show idx.1 / 3 = k.1; omega)
    simp only [dtIntersect, h1, h2]
  have F2 : ∀ (g : ℕ) (P : PantsDecomp g) (z : DTCurve P) (idx : Fin (9 * g - 9))
      (k : Fin (3 * g - 3)), idx.1 = 3 * k.1 + 2 →
      dtIntersect P z idx =
        dualCoeff P k * (z.t k - (z.m k : ℤ)).natAbs + returnOffset P z.m k := by
    intro g P z idx k h
    have h1 : idx.1 % 3 = 2 := by omega
    have h2 : (⟨idx.1 / 3, by have := idx.2; omega⟩ : Fin (3 * g - 3)) = k :=
      Fin.ext (by show idx.1 / 3 = k.1; omega)
    simp only [dtIntersect, h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g _
    refine ⟨{
      cuff := fun p i => ⟨(3 * p.1 + i.1) / 2, by have := p.2; have := i.2; omega⟩
      adj := fun k =>
        ((⟨2 * k.1 / 3, by have := k.2; omega⟩, ⟨2 * k.1 % 3, by omega⟩),
          (⟨(2 * k.1 + 1) / 3, by have := k.2; omega⟩, ⟨(2 * k.1 + 1) % 3, by omega⟩))
      adj_ne := ?_
      adj_cuff_fst := ?_
      adj_cuff_snd := ?_
      cuff_mem_adj := ?_ }⟩
    · intro k h
      have hk := k.2
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      omega
    · intro k
      have hk := k.2
      refine Fin.ext ?_
      show (3 * (2 * k.1 / 3) + 2 * k.1 % 3) / 2 = k.1
      omega
    · intro k
      have hk := k.2
      refine Fin.ext ?_
      show (3 * ((2 * k.1 + 1) / 3) + (2 * k.1 + 1) % 3) / 2 = k.1
      omega
    · intro p i
      have hp := p.2
      have hi := i.2
      by_cases h : (3 * p.1 + i.1) % 2 = 0
      · refine Or.inl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
        · show p.1 = 2 * ((3 * p.1 + i.1) / 2) / 3
          omega
        · show i.1 = 2 * ((3 * p.1 + i.1) / 2) % 3
          omega
      · refine Or.inr (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
        · show p.1 = (2 * ((3 * p.1 + i.1) / 2) + 1) / 3
          omega
        · show i.1 = (2 * ((3 * p.1 + i.1) / 2) + 1) % 3
          omega
  · intro g _ P x y hxy
    have hfun : ∀ idx, dtIntersect P x idx = dtIntersect P y idx := fun idx => congrFun hxy idx
    have hm : ∀ k, x.m k = y.m k := by
      intro k
      have hb : 3 * k.1 < 9 * g - 9 := by have := k.2; omega
      have h := hfun ⟨3 * k.1, hb⟩
      rw [F0 g P x ⟨_, hb⟩ k rfl, F0 g P y ⟨_, hb⟩ k rfl] at h
      exact h
    have hmf : x.m = y.m := funext hm
    have ht : ∀ k, x.t k = y.t k := by
      intro k
      have hb1 : 3 * k.1 + 1 < 9 * g - 9 := by have := k.2; omega
      have hb2 : 3 * k.1 + 2 < 9 * g - 9 := by have := k.2; omega
      have h1 := hfun ⟨3 * k.1 + 1, hb1⟩
      rw [F1 g P x ⟨_, hb1⟩ k rfl, F1 g P y ⟨_, hb1⟩ k rfl, hmf] at h1
      have h2 := hfun ⟨3 * k.1 + 2, hb2⟩
      rw [F2 g P x ⟨_, hb2⟩ k rfl, F2 g P y ⟨_, hb2⟩ k rfl, hmf] at h2
      have hc : 0 < dualCoeff P k := by
        unfold dualCoeff
        split <;> omega
      have ha := Nat.eq_of_mul_eq_mul_left hc (Nat.add_right_cancel h1)
      have hb := Nat.eq_of_mul_eq_mul_left hc (Nat.add_right_cancel h2)
      by_cases hm0 : y.m k = 0
      · have h0x := x.twist_nonneg k (by rw [hm k]; exact hm0)
        have h0y := y.twist_nonneg k hm0
        omega
      · omega
    have e2 : x.t = y.t := funext ht
    cases x
    cases y
    simp only [DTCurve.mk.injEq]
    exact ⟨hmf, e2⟩
  · intro g _ P x k
    have hb1 : 3 * k.1 + 1 < 9 * g - 9 := by have := k.2; omega
    have hb2 : 3 * k.1 + 2 < 9 * g - 9 := by have := k.2; omega
    refine ⟨?_, fun j => ?_⟩
    · rw [F2 g P x ⟨_, hb2⟩ k rfl, F1 g P (dehnTwistInv P k x) ⟨_, hb1⟩ k rfl]
      show dualCoeff P k * (x.t k - (x.m k : ℤ)).natAbs + returnOffset P x.m k =
        dualCoeff P k * (if k = k then x.t k - (x.m k : ℤ) else x.t k).natAbs +
          returnOffset P x.m k
      rw [if_pos rfl]
    · have hb : 3 * j.1 < 9 * g - 9 := by have := j.2; omega
      rw [F0 g P (dehnTwist P k x) ⟨_, hb⟩ j rfl, F0 g P x ⟨_, hb⟩ j rfl]
      rfl
  · intro g hg P
    refine ⟨?_, ?_⟩
    · obtain ⟨x0, x1, hm0, hm1, ht0, ht1⟩ : ∃ x0 x1 : DTCurve P,
          (∀ k, x0.m k = 0) ∧ (∀ k, x1.m k = 0) ∧ (∀ k, x0.t k = 0) ∧ (∀ k, x1.t k = 1) :=
        ⟨⟨fun _ => 0, fun _ => 0, fun _ _ => le_refl 0, fun _ => ⟨0, rfl⟩⟩,
          ⟨fun _ => 0, fun _ => 1, fun _ _ => zero_le_one, fun _ => ⟨0, rfl⟩⟩,
          fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      intro hinj
      have h : x0 = x1 := hinj (by
        funext k
        have hb : 3 * k.1 < 9 * g - 9 := by have := k.2; omega
        show dtIntersect P x0 ⟨3 * k.1, hb⟩ = dtIntersect P x1 ⟨3 * k.1, hb⟩
        rw [F0 g P x0 ⟨_, hb⟩ k rfl, F0 g P x1 ⟨_, hb⟩ k rfl, hm0, hm1])
      have h0 := ht0 ⟨0, by omega⟩
      rw [h, ht1] at h0
      omega
    · obtain ⟨y0, y1, hm0, hm1, ht0, ht1⟩ : ∃ y0 y1 : DTCurve P,
          (∀ k, y0.m k = 2) ∧ (∀ k, y1.m k = 2) ∧ (∀ k, y0.t k = 1) ∧ (∀ k, y1.t k = -1) :=
        ⟨⟨fun _ => 2, fun _ => 1, fun _ _ => zero_le_one, fun _ => ⟨3, rfl⟩⟩,
          ⟨fun _ => 2, fun _ => -1, fun _ h => absurd h (by norm_num), fun _ => ⟨3, rfl⟩⟩,
          fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      intro hinj
      have hmf : y0.m = y1.m := funext fun k => by rw [hm0, hm1]
      have h : y0 = y1 := hinj (by
        funext idx
        have hb : 3 * (idx.1 / 2) + idx.1 % 2 < 9 * g - 9 := by have := idx.2; omega
        have hj : idx.1 / 2 < 3 * g - 3 := by have := idx.2; omega
        show dtIntersect P y0 ⟨3 * (idx.1 / 2) + idx.1 % 2, hb⟩ =
          dtIntersect P y1 ⟨3 * (idx.1 / 2) + idx.1 % 2, hb⟩
        rcases Nat.mod_two_eq_zero_or_one idx.1 with h | h
        · have e : 3 * (idx.1 / 2) + idx.1 % 2 = 3 * (idx.1 / 2) := by omega
          rw [F0 g P y0 ⟨_, hb⟩ ⟨idx.1 / 2, hj⟩ e, F0 g P y1 ⟨_, hb⟩ ⟨idx.1 / 2, hj⟩ e,
            hm0, hm1]
        · have e : 3 * (idx.1 / 2) + idx.1 % 2 = 3 * (idx.1 / 2) + 1 := by omega
          have e0 : (y0.t ⟨idx.1 / 2, hj⟩).natAbs = 1 := by simp [ht0]
          have e1 : (y1.t ⟨idx.1 / 2, hj⟩).natAbs = 1 := by simp [ht1]
          rw [F1 g P y0 ⟨_, hb⟩ ⟨idx.1 / 2, hj⟩ e, F1 g P y1 ⟨_, hb⟩ ⟨idx.1 / 2, hj⟩ e,
            e0, e1, hmf])
      have h0 := ht0 ⟨0, by omega⟩
      rw [h, ht1] at h0
      omega

import OMAReductions.R_Erdos342_erdos_342_parts_ii_R1

-- Credit: @Oceanswave
/-! Ulam-sequence uniqueness and quasi-linear difference bridge (`Erdos342.erdos_342.parts.ii.R1.H1`). -/

open Filter
open scoped Classical

private lemma uniqueUlamSum_congr {a b : ℕ → ℕ} {n m : ℕ}
    (h : ∀ k < n, a k = b k) :
    Erdos342.UniqueUlamSum a n m ↔ Erdos342.UniqueUlamSum b n m := by
  unfold Erdos342.UniqueUlamSum
  refine existsUnique_congr fun p => ?_
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [← h p.1 (h1.trans h2), ← h p.2 h2]; exact h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [h p.1 (h1.trans h2), h p.2 h2]; exact h3⟩

private lemma ulam_unique {a b : ℕ → ℕ}
    (ha : Erdos342.IsUlamSequence a) (hb : Erdos342.IsUlamSequence b) :
    ∀ n : ℕ, a n = b n := by
  intro n
  refine Nat.strongRecOn n ?_
  intro k ih
  match k with
  | 0 => exact ha.1.trans hb.1.symm
  | 1 => exact ha.2.1.trans hb.2.1.symm
  | m + 2 =>
    have hm2 : 2 ≤ m + 2 := by omega
    have ha_step := ha.2.2 (m + 2) hm2
    have hb_step := hb.2.2 (m + 2) hm2
    have hprev : a (m + 1) = b (m + 1) := ih (m + 1) (by omega)
    have hiff : ∀ x, Erdos342.UniqueUlamSum a (m + 2) x ↔ Erdos342.UniqueUlamSum b (m + 2) x :=
      fun x => uniqueUlamSum_congr (fun j hj => ih j hj)
    rcases lt_trichotomy (a (m + 2)) (b (m + 2)) with hlt | heq | hgt
    · exfalso
      have hnot := hb_step.2.2 (a (m + 2)) (by simpa [hprev] using ha_step.1) hlt
      exact hnot ((hiff (a (m + 2))).mp ha_step.2.1)
    · exact heq
    · exfalso
      have hnot := ha_step.2.2 (b (m + 2)) (by simpa [← hprev] using hb_step.1) hgt
      exact hnot ((hiff (b (m + 2))).mpr hb_step.2.1)

theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_ii_R1.H1 := by
  rintro ⟨a0, ha0, p, M, D, hp, _hD, hql⟩ a ha
  have heq : a = a0 := funext (ulam_unique ha ha0)
  subst heq
  refine ⟨p, hp, ?_⟩
  filter_upwards [eventually_ge_atTop M] with m hm
  set r : ℕ := m - M
  have hm0 : m = M + 0 * p + r := by omega
  have hmp : m + p = M + 1 * p + r := by omega
  have hm1 : m + 1 = M + 0 * p + (r + 1) := by omega
  have hmp1 : m + p + 1 = M + 1 * p + (r + 1) := by omega
  have ha_mp : a (m + p) = a m + D := by
    have h1 := hql 1 r
    have h0 := hql 0 r
    rw [← hmp] at h1
    rw [← hm0] at h0
    omega
  have ha_mp1 : a (m + p + 1) = a (m + 1) + D := by
    have h1 := hql 1 (r + 1)
    have h0 := hql 0 (r + 1)
    rw [← hmp1] at h1
    rw [← hm1] at h0
    omega
  rw [ha_mp1, ha_mp]
  push_cast
  omega

import OMAStatements.S_mo_342444
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342444.main := by
  intro S h0 hneg hP
  have hne : S.Nonempty := ⟨0, h0⟩
  have hle : ∀ x ∈ S, x ≤ S.max' hne := fun x hx => S.le_max' x hx
  have hMS : S.max' hne ∈ S := S.max'_mem hne
  generalize S.max' hne = M at hle hMS
  have habs : ∀ x ∈ S, -M ≤ x := fun x hx => by have := hle (-x) (hneg x hx); linarith
  have hM0 : 0 ≤ M := hle 0 h0
  rcases eq_or_lt_of_le hM0 with hM | hMpos
  · refine ⟨0, 0, fun x => ⟨fun hx => ⟨0, by simp, ?_⟩, ?_⟩⟩
    · have := hle x hx; have := habs x hx; simp; linarith
    · rintro ⟨k, _, rfl⟩; simpa using h0
  have notin : ∀ y, M < y → y ∉ S := fun y hy hyS => by have := hle y hyS; linarith
  have notin' : ∀ y, y < -M → y ∉ S := fun y hy hyS => by have := habs y hyS; linarith
  have F1 : ∀ x ∈ S, ∀ y ∈ S, 0 < x → 0 < y → y - x ∈ S := by
    intro x hx y hy hx0 hy0
    rcases hP x hx y hy (-M) (hneg M hMS) with h | h | h
    · exact h
    · exact absurd h (notin' _ (by linarith))
    · exact absurd h (notin _ (by linarith))
  have F2 : ∀ x ∈ S, 0 < x → M - x ∈ S := by
    intro x hx hx0
    rcases hP (-M) (hneg M hMS) x hx M hMS with h | h | h
    · exact absurd h (notin _ (by linarith))
    · exact h
    · exact absurd h (notin' _ (by linarith))
  have F3 : ∀ a ∈ S, ∀ b ∈ S, 0 < a → 0 < b → a + b ≤ M → a + b ∈ S := by
    intro a ha b hb ha0 hb0 hab
    have h1 : M - a ∈ S := F2 a ha ha0
    have h2 : M - a - b ∈ S := F1 b hb (M - a) h1 hb0 (by linarith)
    rcases eq_or_lt_of_le (show 0 ≤ M - a - b by linarith) with h | h
    · have e : a + b = M := by linarith
      rw [e]; exact hMS
    · have h3 := F2 _ h2 h
      have e : M - (M - a - b) = a + b := by ring
      rwa [e] at h3
  have hTne : (S.filter (fun x => 0 < x)).Nonempty := ⟨M, Finset.mem_filter.mpr ⟨hMS, hMpos⟩⟩
  have hdT : (S.filter (fun x => 0 < x)).min' hTne ∈ S.filter (fun x => 0 < x) :=
    Finset.min'_mem _ hTne
  have hdmin : ∀ x ∈ S, 0 < x → (S.filter (fun x => 0 < x)).min' hTne ≤ x := fun x hx hx0 =>
    Finset.min'_le _ x (Finset.mem_filter.mpr ⟨hx, hx0⟩)
  generalize (S.filter (fun x => 0 < x)).min' hTne = d at hdT hdmin
  have hdS : d ∈ S := (Finset.mem_filter.mp hdT).1
  have hd0 : 0 < d := (Finset.mem_filter.mp hdT).2
  have G1 : ∀ k : ℕ, (k : ℤ) * d ≤ M → (k : ℤ) * d ∈ S := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      push_cast at hk
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simpa using hdS
      · have hkpos : 0 < (k : ℤ) * d := by positivity
        have hkS := ih (by linarith)
        have h4 := F3 _ hkS d hdS hkpos hd0 (by linarith)
        have e : ((k + 1 : ℕ) : ℤ) * d = (k : ℤ) * d + d := by push_cast; ring
        rw [e]; exact h4
  have G2 : ∀ x ∈ S, 0 < x → d ∣ x := by
    intro x hx hx0
    have hr0 : 0 ≤ x % d := Int.emod_nonneg x (ne_of_gt hd0)
    have hrd : x % d < d := Int.emod_lt_of_pos x hd0
    have hdiv : d * (x / d) + x % d = x := Int.mul_ediv_add_emod x d
    rcases eq_or_lt_of_le hr0 with h | h
    · exact Int.dvd_of_emod_eq_zero h.symm
    · exfalso
      have hq0 : 0 ≤ x / d := Int.ediv_nonneg hx0.le hd0.le
      rcases eq_or_lt_of_le hq0 with hq | hq
      · rw [← hq] at hdiv
        have := hdmin x hx hx0
        linarith
      · have hqd : d * (x / d) ≤ M := by have := hle x hx; linarith
        have hqS : (((x / d).toNat : ℕ) : ℤ) * d ∈ S := by
          apply G1
          rw [Int.toNat_of_nonneg hq0]; linarith
        rw [Int.toNat_of_nonneg hq0] at hqS
        have h5 := F1 _ hqS x hx (by positivity) hx0
        have h6 := hdmin _ h5 (by linarith)
        linarith
  obtain ⟨m, hm⟩ := G2 M hMS hMpos
  have hm0 : 0 < m := by
    by_contra hc
    push_neg at hc
    have : d * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd0.le hc
    linarith
  refine ⟨d, m, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · rcases lt_trichotomy x 0 with h | h | h
    · obtain ⟨k, hk⟩ := G2 (-x) (hneg x hx) (by linarith)
      have hk0 : 0 < k := by
        by_contra hc
        push_neg at hc
        have : d * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd0.le hc
        linarith
      have hkm : k ≤ m := by
        have := hle (-x) (hneg x hx)
        have h7 : d * k ≤ d * m := by linarith
        exact le_of_mul_le_mul_left h7 hd0
      refine ⟨-k, ?_, by linarith⟩
      rw [abs_neg, abs_of_pos hk0]; exact hkm
    · exact ⟨0, by rw [abs_zero]; exact hm0.le, by rw [h]; ring⟩
    · obtain ⟨k, hk⟩ := G2 x hx h
      have hk0 : 0 < k := by
        by_contra hc
        push_neg at hc
        have : d * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd0.le hc
        linarith
      have hkm : k ≤ m := by
        have := hle x hx
        have h7 : d * k ≤ d * m := by linarith
        exact le_of_mul_le_mul_left h7 hd0
      refine ⟨k, ?_, by rw [hk]; ring⟩
      rw [abs_of_pos hk0]; exact hkm
  · rintro ⟨k, hk, rfl⟩
    have hk' := abs_le.mp hk
    rcases le_or_gt 0 k with h | h
    · have h8 := G1 k.toNat (by
        rw [Int.toNat_of_nonneg h]
        have := mul_le_mul_of_nonneg_right hk'.2 hd0.le
        linarith)
      rwa [Int.toNat_of_nonneg h] at h8
    · have h8 := G1 (-k).toNat (by
        rw [Int.toNat_of_nonneg (by linarith)]
        have := mul_le_mul_of_nonneg_right (show -k ≤ m by linarith) hd0.le
        linarith)
      rw [Int.toNat_of_nonneg (by linarith)] at h8
      have h9 := hneg _ h8
      have e : -(-k * d) = k * d := by ring
      rwa [e] at h9

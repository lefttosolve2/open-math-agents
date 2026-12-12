import OMAStatements.S_mo_359597

open OMA.S_mo_359597

theorem OMA.solution : type_of% @OMA.S_mo_359597.main := by
  classical
  intro k n i
  have hpos : ∀ {a}, a ∈ coins k n → 0 < a := fun h =>
    Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers (Finset.mem_filter.mp h).2)
  have hlen_le : ∀ L : List ℕ, (∀ a ∈ L, a ∈ coins k n) → L.length ≤ L.sum := fun L H => by
    induction L with
    | nil => simp
    | cons a L ih =>
      have := hpos (H a (by simp)); have := ih fun x hx => H x (by simp [hx]); simp; omega
  have hsplit : ∀ {a}, a ∈ coins k n → 1 < a → ∃ b c, b ∈ coins k n ∧ c ∈ coins k n ∧ b + c = a := by
    intro a h ha
    obtain ⟨hl, hs⟩ := Finset.mem_filter.mp h
    have han := Finset.mem_range.mp hl
    let p := a.minFac
    have hp := Nat.minFac_prime (by omega : a ≠ 1)
    obtain ⟨b, hb⟩ := Nat.minFac_dvd a
    change a = p * b at hb
    have hpk := Nat.mem_smoothNumbers'.mp hs p hp ⟨b, hb⟩
    have hbs := Nat.mem_smoothNumbers_of_dvd hs ⟨p, by simpa [mul_comm] using hb⟩
    have hcs := Nat.mul_mem_smoothNumbers
      (Nat.mem_smoothNumbers_of_lt (show 0 < p - 1 by have := hp.two_le; omega) (show p - 1 < k + 1 by omega)) hbs
    have hm : ∀ x ≤ a, x ∈ Nat.smoothNumbers (k + 1) → x ∈ coins k n :=
      fun x hx hs' => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs'⟩
    have hble : b ≤ p * b := Nat.le_mul_of_pos_left _ hp.pos
    have hsum : b + (p - 1) * b = a := by rw [hb, Nat.sub_mul]; simp; omega
    exact ⟨b, (p - 1) * b, hm _ (by omega) hbs, hm _ (by omega) hcs, hsum⟩
  have hext : ∀ L : List ℕ, (∀ a ∈ L, a ∈ coins k n) → L.length < L.sum →
      ∃ R : List ℕ, (∀ a ∈ R, a ∈ coins k n) ∧ R.length = L.length + 1 ∧ R.sum = L.sum := by
    intro L; induction L with
    | nil => simp
    | cons a L ih =>
      intro H h
      have ht : ∀ x ∈ L, x ∈ coins k n := fun x hx => H x (by simp [hx])
      by_cases ha : 1 < a
      · obtain ⟨b, c, hb, hc, he⟩ := hsplit (H a (by simp)) ha
        exact ⟨b :: c :: L, by simpa [hb, hc] using ht, by simp, by simp; omega⟩
      · simp only [List.length_cons, List.sum_cons] at h
        obtain ⟨R, hR, hlen, hs⟩ := ih ht (by omega)
        exact ⟨a :: R, by simpa [H a (by simp)] using hR, by simp [hlen], by simp [hs]⟩
  have hcost : ∀ t j : ℕ, minTerms k n t ≤ j ↔
      ∃ L : List ℕ, (∀ a ∈ L, a ∈ coins k n) ∧ L.length ≤ j ∧ L.sum = t := by
    intro t; induction t using Nat.strong_induction_on with | h t ih =>
    intro j; cases t with
    | zero => exact ⟨fun _ => ⟨[], by simp, by simp, by simp⟩, fun _ => by simp [minTerms]⟩
    | succ t =>
      rw [minTerms, Finset.inf_le_iff (ENat.natCast_lt_top j)]
      constructor
      · rintro ⟨m, -, hm⟩; split at hm
        next ha =>
          cases j with
          | zero => simp at hm
          | succ j =>
            rw [Nat.cast_succ, ENat.add_le_add_iff_right (by simp)] at hm
            obtain ⟨L, hL, hl, hs⟩ := (ih m m.isLt j).mp hm
            exact ⟨(t + 1 - m.val) :: L, by simpa [ha] using hL, by simpa using hl, by simp [hs]⟩
        next => simp at hm
      · rintro ⟨L, hL, hl, hs⟩; cases L with
        | nil => simp at hs
        | cons a L =>
          have hA := hL a (by simp); have := hpos hA
          simp only [List.sum_cons, List.length_cons] at hs hl
          refine ⟨⟨L.sum, by omega⟩, Finset.mem_univ _, ?_⟩
          simp only [show t + 1 - L.sum = a by omega, hA, if_true]
          have := (ih L.sum (by omega) L.length).mpr ⟨L, fun x hx => hL x (by simp [hx]), le_rfl, rfl⟩
          exact (add_le_add this le_rfl).trans (show (L.length : ℕ∞) + 1 ≤ j by exact_mod_cast hl)
  unfold sumsetBelow; congr 1; ext t; simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨L, hL, rfl, rfl⟩; exact ⟨(hcost ..).mpr ⟨L, hL, le_rfl, rfl⟩, hlen_le L hL⟩
  · rintro ⟨hc, hi⟩
    obtain ⟨L, hL, hl, hs⟩ := (hcost ..).mp hc
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
    clear hl hc
    induction d with
    | zero => exact ⟨L, hL, by simp, hs⟩
    | succ d ih =>
      obtain ⟨R, hR, hr, hr'⟩ := ih (by omega)
      obtain ⟨Q, hQ, hq, hq'⟩ := hext R hR (by omega)
      exact ⟨Q, hQ, by omega, hq'.trans hr'⟩

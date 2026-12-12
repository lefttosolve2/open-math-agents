import OMAStatements.S_arxiv_2007_00182

open OMA.S_arxiv_2007_00182

private theorem cycle_endpoint (k d : ℕ) (hk : 0 < k) (ho : Odd k) (hd : d ≤ k)
    (f : ℕ → ZMod k) (hclosed : f k = f 0) (hs : ∀ i < k, step (f i) (f (i+1))) :
    f d = f 0 + d ∨ f d = f 0 - d := by
  classical
  let a (i : ℕ) : ℤ := if f (i+1) = f i + 1 then 1 else -1
  let s (i : ℕ) : ℤ := ∑ j ∈ Finset.range i, a j
  have hsign (i : ℕ) : a i = 1 ∨ a i = -1 := by
    by_cases h : f (i+1) = f i + 1 <;> simp [a, h]
  have hrec (i : ℕ) : s (i+1) = s i + a i := Finset.sum_range_succ _ _
  have hsum (i : ℕ) (hi : i ≤ k) : f i = f 0 + (s i : ZMod k) := by
    induction i with
    | zero => simp [s]
    | succ i ih =>
      have hi' : i < k := by omega
      have he : f (i+1) = f i + (a i : ZMod k) := by
        by_cases h : f (i+1) = f i + 1
        · simpa [a, h]
        · have hm := (hs i hi').resolve_left h
          simpa [a, h, sub_eq_add_neg] using hm
      rw [he, ih hi'.le, hrec, Int.cast_add, add_assoc]
  have hbound (i n : ℕ) : s i - n ≤ s (i+n) ∧ s (i+n) ≤ s i + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      change s i - (↑(n+1) : ℤ) ≤ s (i+n+1) ∧ s (i+n+1) ≤ s i + (↑(n+1) : ℤ)
      rw [hrec]
      rcases hsign (i+n) with ha | ha <;> omega
  have hpar (i : ℕ) : s i % 2 = (i : ℤ) % 2 := by
    induction i with
    | zero => simp [s]
    | succ i ih =>
      rw [hrec]
      rcases hsign i with ha | ha <;> omega
  have hne : s k ≠ 0 := by
    obtain ⟨j, hj⟩ := ho
    have hp := hpar k
    omega
  have hz : (s k : ZMod k) = 0 := by
    have hh := hsum k le_rfl
    rw [hclosed, left_eq_add] at hh
    exact hh
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (s k) k).mp hz
  have hb := hbound 0 k
  have h0 : s 0 = 0 := by simp [s]
  rw [h0, Nat.zero_add] at hb
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hq' : q = 1 ∨ q = -1 := by
    by_contra! h
    have hq0 : q ≠ 0 := by intro hzero; exact hne (by simp [hq, hzero])
    have hr : q ≤ -2 ∨ 2 ≤ q := by omega
    rcases hr with hr | hr
    · nlinarith [mul_nonneg hk'.le (show 0 ≤ -2 - q by omega)]
    · nlinarith [mul_nonneg hk'.le (show 0 ≤ q - 2 by omega)]
  have hlast := hbound d (k-d)
  rw [Nat.add_sub_of_le hd] at hlast
  have hfirst := hbound 0 d
  rw [h0, Nat.zero_add] at hfirst
  rcases hq' with hpos | hneg
  · have hkd : s k = k := by simp [hq, hpos]
    have hsd : s d = d := by omega
    left
    simpa [hsd] using hsum d hd
  · have hkd : s k = -(k : ℤ) := by simp [hq, hneg]
    have hsd : s d = -(d : ℤ) := by omega
    right
    simpa [hsd, sub_eq_add_neg] using hsum d hd

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_00182.main := by
  intro V G d k hk hodd _ hd hcop
  have hkpos : 0 < k := by omega
  let u := ZMod.unitOfCoprime d hcop
  have hu : (u : ZMod k) = d := ZMod.coe_unitOfCoprime d hcop
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun x => (d : ZMod k) * c x, fun x y hxy => ?_⟩
    rcases hc x y hxy with h | h
    · refine ⟨fun i => (d : ZMod k) * c x + i, by simp, ?_, by simp, ?_⟩
      · dsimp
        rw [h, mul_add, mul_one]
      · intro i _
        left
        push_cast
        ring
    · refine ⟨fun i => (d : ZMod k) * c x - i, by simp, ?_, by simp, ?_⟩
      · dsimp
        rw [h, mul_sub, mul_one]
      · intro i _
        right
        push_cast
        ring
  · rintro ⟨c, hc⟩
    refine ⟨fun x => (↑u⁻¹ : ZMod k) * c x, fun x y hxy => ?_⟩
    obtain ⟨f, h0, hd', hk', hs⟩ := hc x y hxy
    have hinv : (↑u⁻¹ : ZMod k) * d = 1 := by
      rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rcases cycle_endpoint k d hkpos hodd hd.le f hk' hs with h | h
    · rw [h0, hd'] at h
      exact Or.inl (by dsimp; rw [h, mul_add, hinv])
    · rw [h0, hd'] at h
      exact Or.inr (by dsimp; rw [h, mul_sub, hinv])

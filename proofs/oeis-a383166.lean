import OMAStatements.S_oeis_a383166

namespace OMA.S_oeis_a383166_Proof

open OMA.S_oeis_a383166

private lemma dvd_stirlingFirst_one (m : ℕ) (hm : 0 < m) :
    ∀ k : ℕ, m + 1 ≤ k → m ∣ Nat.stirlingFirst k 1 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Nat.stirlingFirst_succ_succ]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
    rw [Nat.stirlingFirst_succ_zero, add_zero]
    exact dvd_mul_right _ _
  | succ k hk ih =>
    rw [Nat.stirlingFirst_succ_succ]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.stirlingFirst_succ_zero, add_zero]
    exact dvd_mul_of_dvd_right ih _

private lemma dvd_stirlingFirst_two (m : ℕ) (hm : 0 < m) :
    ∀ k : ℕ, 2 * m + 1 ≤ k → m ∣ Nat.stirlingFirst k 2 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Nat.stirlingFirst_succ_succ]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left m 2) _)
      (dvd_stirlingFirst_one m hm (2 * m) (by omega))
  | succ k hk ih =>
    rw [Nat.stirlingFirst_succ_succ]
    exact dvd_add (dvd_mul_of_dvd_right ih _)
      (dvd_stirlingFirst_one m hm k (by omega))

private lemma dvd_stirlingFirst_three (m : ℕ) (hm : 0 < m) :
    ∀ k : ℕ, 3 * m + 1 ≤ k → m ∣ Nat.stirlingFirst k 3 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Nat.stirlingFirst_succ_succ]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left m 3) _)
      (dvd_stirlingFirst_two m hm (3 * m) (by omega))
  | succ k hk ih =>
    rw [Nat.stirlingFirst_succ_succ]
    exact dvd_add (dvd_mul_of_dvd_right ih _)
      (dvd_stirlingFirst_two m hm k (by omega))

private lemma a_cast_zmod (m : ℕ) (hm : 0 < m) (t : ℕ) :
    ((a (3 * m + t) : ℤ) : ZMod m) =
      ∑ k : Fin (3 * m + 1),
        (2 : ZMod m) ^ t * (2 : ZMod m) ^ (3 * m - k.1) *
          (Nat.stirlingSecond (3 * m + t) k.1 : ZMod m) *
          ((-1 : ZMod m) ^ (k.1 + 3) * (Nat.stirlingFirst k.1 3 : ZMod m)) := by
  unfold a
  push_cast
  have hsub : Finset.range (3 * m + 1) ⊆ Finset.range (3 * m + t + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hexp : 3 * m + t - k.1 = t + (3 * m - k.1) := by omega
    rw [hexp, pow_add]
  · intro k hk hkn
    have hkge : 3 * m + 1 ≤ k := by
      simp only [Finset.mem_range] at hk hkn
      omega
    have hdvd : m ∣ Nat.stirlingFirst k 3 := dvd_stirlingFirst_three m hm k hkge
    have hzero : (Nat.stirlingFirst k 3 : ZMod m) = 0 :=
      (ZMod.natCast_eq_zero_iff (Nat.stirlingFirst k 3) m).mpr hdvd
    rw [hzero, mul_zero, mul_zero]

private def step (m : ℕ) :
    ZMod m × (Fin (3 * m + 1) → ZMod m) → ZMod m × (Fin (3 * m + 1) → ZMod m)
  | (p, f) =>
    (2 * p, fun k =>
      if h : k.1 = 0 then 0
      else (k.1 : ZMod m) * f k + f ⟨k.1 - 1, by omega⟩)

private def state (m t : ℕ) : ZMod m × (Fin (3 * m + 1) → ZMod m) :=
  ((2 : ZMod m) ^ t, fun k => (Nat.stirlingSecond (3 * m + t) k.1 : ZMod m))

private lemma state_succ (m t : ℕ) : state m (t + 1) = step m (state m t) := by
  ext
  · simp [state, step, pow_succ']
  · simp only [state, step]
    rename_i k
    split_ifs with hk
    · rw [hk]
      have : 3 * m + (t + 1) = (3 * m + t) + 1 := by omega
      rw [this, Nat.stirlingSecond_succ_zero]
      simp
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have h1 : 3 * m + (t + 1) = (3 * m + t) + 1 := by omega
      rw [h1, hj, Nat.stirlingSecond_succ_succ]
      simp [Nat.succ_sub_one]

end OMA.S_oeis_a383166_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a383166.main := by
  intro m hm
  have : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hm⟩
  obtain ⟨t₁, t₂, hne, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (OMA.S_oeis_a383166_Proof.state m)
  have hlt : ∃ a b : ℕ, a < b ∧
      OMA.S_oeis_a383166_Proof.state m a = OMA.S_oeis_a383166_Proof.state m b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨t₁, t₂, h, heq⟩
    · exact ⟨t₂, t₁, h, heq.symm⟩
  rcases hlt with ⟨t₁, t₂, hlt, heq⟩
  refine ⟨3 * m + t₁, t₂ - t₁, by omega, ?_⟩
  have hper : ∀ d : ℕ,
      OMA.S_oeis_a383166_Proof.state m (t₁ + d + (t₂ - t₁)) =
        OMA.S_oeis_a383166_Proof.state m (t₁ + d) := by
    intro d
    induction d with
    | zero =>
      have : t₁ + 0 + (t₂ - t₁) = t₂ := by omega
      rw [this, add_zero, heq]
    | succ d ih =>
      have h1 : t₁ + (d + 1) + (t₂ - t₁) = (t₁ + d + (t₂ - t₁)) + 1 := by omega
      have h2 : t₁ + (d + 1) = (t₁ + d) + 1 := by omega
      rw [h1, h2, OMA.S_oeis_a383166_Proof.state_succ, OMA.S_oeis_a383166_Proof.state_succ, ih]
  intro n hn
  set d := n - (3 * m + t₁)
  have hn_eq : n = 3 * m + (t₁ + d) := by omega
  have hnp_eq : n + (t₂ - t₁) = 3 * m + (t₁ + d + (t₂ - t₁)) := by omega
  have hst := hper d
  have h1 : (2 : ZMod m) ^ (t₁ + d + (t₂ - t₁)) = (2 : ZMod m) ^ (t₁ + d) :=
    congrArg Prod.fst hst
  have h2 : ∀ k : Fin (3 * m + 1),
      (Nat.stirlingSecond (3 * m + (t₁ + d + (t₂ - t₁))) k.1 : ZMod m) =
        (Nat.stirlingSecond (3 * m + (t₁ + d)) k.1 : ZMod m) := fun k =>
    congrFun (congrArg Prod.snd hst) k
  have hzmod : ((OMA.S_oeis_a383166.a (n + (t₂ - t₁)) - OMA.S_oeis_a383166.a n : ℤ) : ZMod m) = 0 := by
    rw [Int.cast_sub, hnp_eq, hn_eq,
      OMA.S_oeis_a383166_Proof.a_cast_zmod m hm,
      OMA.S_oeis_a383166_Proof.a_cast_zmod m hm,
      sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h1, h2 k]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hzmod

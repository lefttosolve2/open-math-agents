import OMAStatements.S_mo_340082

open OMA.S_mo_340082

namespace OMA.X_mo_340082

private def shift (n i : ℕ) : ℕ :=
  i + if n % 2 = 0 ∧ n ≤ 2 * i then 1 else 0

private lemma shift_lt {m n i : ℕ} (hmn : m < n) (hi : i < m) :
    shift n i < n := by
  unfold shift
  split <;> omega

private lemma shift_inj {n i j : ℕ} (h : shift n i = shift n j) : i = j := by
  unfold shift at h
  split at h <;> split at h <;> omega

private lemma add_mod_inj {n a b c : ℕ} (ha : a < n) (hb : b < n)
    (hc : c < n) (h : (a + c) % n = (b + c) % n) : a = b := by
  have mod_eq (x : ℕ) (hx : x < 2 * n) :
      x % n = if x < n then x else x - n := by
    split
    · exact Nat.mod_eq_of_lt ‹x < n›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [mod_eq _ (by omega), mod_eq _ (by omega)] at h
  split at h <;> split at h <;> omega

private lemma diag_inj {m n i j : ℕ} (hmn : m < n) (hi : i < m) (hj : j < m)
    (h : (shift n i + i) % n = (shift n j + j) % n) : i = j := by
  have mod_eq (x : ℕ) (hx : x < 2 * n) :
      x % n = if x < n then x else x - n := by
    split
    · exact Nat.mod_eq_of_lt ‹x < n›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hn (k : ℕ) (hk : k < m) : shift n k + k < 2 * n := by
    have := shift_lt hmn hk
    omega
  rw [mod_eq _ (hn i hi), mod_eq _ (hn j hj)] at h
  unfold shift at h
  split at h <;> split at h <;> split at h <;> split at h <;> omega

private lemma rectangle {m n p : ℕ} (hm : 0 < m) (hmn : m < n) (hnp : n ≤ p) :
    ∃ fill : Fin m → Fin n → Fin p, RainbowLatin m n p fill := by
  let fill (i : Fin m) (j : Fin n) : Fin p :=
    ⟨(shift n i + j) % n, (Nat.mod_lt _ (by omega)).trans_le hnp⟩
  refine ⟨fill, ?_, ?_, ?_⟩
  · intro i a b h
    apply Fin.ext
    apply add_mod_inj a.isLt b.isLt (shift_lt hmn i.isLt)
    simpa only [fill, add_comm] using congrArg Fin.val h
  · intro j a b h
    apply Fin.ext
    exact shift_inj (add_mod_inj (shift_lt hmn a.isLt) (shift_lt hmn b.isLt)
      j.isLt (congrArg Fin.val h))
  · intro a b h
    apply Fin.ext
    exact diag_inj hmn (a.isLt.trans_le (min_le_left _ _))
      (b.isLt.trans_le (min_le_left _ _)) (congrArg Fin.val h)

end OMA.X_mo_340082

open OMA.X_mo_340082

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_340082.main := by
  intro m n p hm hn hne hp
  rcases lt_or_gt_of_ne hne with h | h
  · exact rectangle hm h ((le_max_right _ _).trans hp)
  · obtain ⟨fill, hrow, hcol, hd⟩ := rectangle hn h ((le_max_left _ _).trans hp)
    refine ⟨fun i j => fill j i, hcol, hrow, ?_⟩
    intro a b hab
    let a' : Fin (min n m) := ⟨a.val, by simpa only [min_comm m n] using a.isLt⟩
    let b' : Fin (min n m) := ⟨b.val, by simpa only [min_comm m n] using b.isLt⟩
    exact Fin.ext (congrArg (fun k : Fin (min n m) => k.val) (hd (a₁ := a') (a₂ := b') hab))

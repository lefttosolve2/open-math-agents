import OMAStatements.S_mo_445534

namespace OMA.S_mo_445534

def vF (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, j => if 0 < j ∧ j % m = 0 then vF m f (j / m) + 1 else 0

def CF (m k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, j => if j = 0 then 1 else
      ∑ i ∈ Finset.range (vF m (j + 1) j + k + 1), CF m k f (m ^ i * ((j / m ^ vF m (j + 1) j) / m))

lemma vF_spec (m : ℕ) (hm : 2 ≤ m) : ∀ f j, 0 < j → j ≤ f →
    ∃ t, j = m ^ vF m f j * t ∧ t % m ≠ 0 := by
  intro f
  induction f with
  | zero => intro j hj hjf; omega
  | succ f ih =>
    intro j hj hjf
    simp only [vF]
    by_cases h : 0 < j ∧ j % m = 0
    · rw [if_pos h]
      obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero h.2
      have hdiv : j / m = u := by rw [hu]; exact Nat.mul_div_cancel_left u (by omega)
      have hu0 : 0 < u := by
        rcases Nat.eq_zero_or_pos u with h0 | h0
        · rw [h0] at hu; omega
        · exact h0
      have hlt : u < j := by nlinarith
      rw [hdiv]
      obtain ⟨t, ht, ht2⟩ := ih u hu0 (by omega)
      refine ⟨t, ?_, ht2⟩
      calc j = m * u := hu
        _ = m * (m ^ vF m f u * t) := by rw [← ht]
        _ = m ^ (vF m f u + 1) * t := by ring
    · rw [if_neg h]
      refine ⟨j, by simp, ?_⟩
      intro h0
      exact h ⟨hj, h0⟩

lemma CF_eq (m k : ℕ) (hm : 2 ≤ m) (hk : k ≤ 1) (c : ℕ → ℕ) (c0 : c 0 = 1)
    (hc : ∀ p n r : ℕ, 1 ≤ r → r < m →
      c (m ^ p * (m * n + r)) = ∑ j ∈ Finset.range (p + k + 1), c (m ^ j * n)) :
    ∀ f j, j < f → CF m k f j = c j := by
  intro f
  induction f with
  | zero => intro j hj; omega
  | succ f ih =>
    intro j hj
    simp only [CF]
    by_cases h0 : j = 0
    · subst h0; simp [c0]
    rw [if_neg h0]
    obtain ⟨t, ht, ht2⟩ := vF_spec m hm (j + 1) j (by omega) (by omega)
    generalize hv : vF m (j + 1) j = v at ht ⊢
    have hpos : 0 < m ^ v := by positivity
    have hdt : j / m ^ v = t := by rw [ht]; exact Nat.mul_div_cancel_left t hpos
    rw [hdt]
    have hr1 : 1 ≤ t % m := by omega
    have hr2 : t % m < m := Nat.mod_lt _ (by omega)
    have htm : t = m * (t / m) + t % m := (Nat.div_add_mod t m).symm
    have hcj := hc v (t / m) (t % m) hr1 hr2
    rw [← htm, ← ht] at hcj
    rw [hcj]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    apply ih
    have h1 : m ^ i ≤ m ^ (v + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : m ^ i * (t / m) ≤ m ^ (v + 1) * (t / m) := Nat.mul_le_mul_right _ h1
    have h3 : m ^ (v + 1) * (t / m) = m ^ v * (m * (t / m)) := by ring
    have h4 : m ^ v * (m * (t / m)) < m ^ v * (m * (t / m) + t % m) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hpos
    rw [← htm, ← ht] at h4
    omega

end OMA.S_mo_445534

open OMA.S_mo_445534 in
theorem OMA.solution : type_of% @OMA.S_mo_445534.main := by
  intro m hm k hk c c0 hc
  simp only [Finset.mem_Icc, Finset.mem_range] at hm hk
  have ha : ∀ j, c j = CF m k (j + 1) j := fun j =>
    (CF_eq m k (by omega) (by omega) c c0 hc (j + 1) j (by omega)).symm
  simp only [ha]
  clear ha hc c0
  obtain ⟨hm1, hm2⟩ := hm
  interval_cases m <;> interval_cases k <;> decide +kernel

import FormalConjectures.ErdosProblems.«384»

/-! Short elementary proof of Ecklund's theorem (Erdős Problem 384).
By symmetry reduce to `2 * k ≤ n`; assuming every prime divisor `p ∣ C(n, k)` satisfies
`n < 2 * p`, every composite `a ≤ n` is coprime to `C(n, k)`. Applying this to standard
binomial identities forces `n` and `n - k + 1` prime, `k + 1 ∣ n - k`, and
`n - 1, n - k + 2 ∣ k * (k - 1)`, leaving only `(n, k) = (7, 3)`. -/

theorem OMA.solution : type_of% @Erdos384.erdos_384 := by
  intro n k hk hkn h₃ h₄
  wlog hkm : 2 * k ≤ n generalizing k
  · simpa [Nat.choose_symm (by omega : k ≤ n)] using
      this (n - k) (by omega) (by omega) (by grind) (by grind) (by omega)
  by_contra hex
  have hA (p : ℕ) (hp : p.Prime) (hd : p ∣ n.choose k) : n < 2 * p :=
    by_contra fun h => hex ⟨p, hp, hd, by omega⟩
  set m := n - k; set j := k - 2; set N := n.choose k
  have cancel {a b} (ha0 : 0 < a) (han : a ≤ n) (hnp : ¬a.Prime) (hd : a ∣ N * b) : a ∣ b :=
    Nat.Coprime.dvd_of_dvd_mul_left (by
      by_contra h; obtain ⟨p, hp, ⟨c, rfl⟩, hpN⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have := hA p hp hpN
      rcases c with _ | _ | c
      · simp at ha0
      · exact hnp (by simpa using hp)
      · nlinarith) hd
  have ev {a b} (h4 : 4 ≤ a) (han : a ≤ n) (h2 : a % 2 = 0) (hd : a ∣ N * b) : a ∣ b :=
    cancel (by omega) han (fun hp => by rcases hp.eq_two_or_odd with h | h <;> omega) hd
  have I1 : n * (n - 1).choose (k - 1) = N * k := by
    simpa [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] using
      Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  have I2 : N * k = n.choose (k - 1) * (m + 1) := by
    simpa [show k - 1 + 1 = k by omega, show n - (k - 1) = m + 1 by omega] using
      Nat.choose_succ_right_eq n (k - 1)
  have hnP : n.Prime := by_contra fun h =>
    absurd (Nat.le_of_dvd (by omega) (cancel (b := k) (by omega) le_rfl h ⟨_, I1.symm⟩)) (by omega)
  have hmP : (m + 1).Prime := by_contra fun h =>
    absurd (Nat.le_of_dvd (by omega) (cancel (b := k) (by omega) (by omega) h (Dvd.intro_left _ I2.symm))) (by omega)
  have hn_odd : n % 2 = 1 := hnP.eq_two_or_odd.resolve_left (by omega)
  have hm_odd : (m + 1) % 2 = 1 := hmP.eq_two_or_odd.resolve_left (by omega)
  have F2 : (j + 3) ∣ m := ev (by omega) (by omega) (by omega) (Dvd.intro_left (n.choose (k + 1)) (by
    simpa [show j + 3 = k + 1 by omega, show n - k = m by omega] using
      Nat.choose_succ_right_eq n k))
  have F3 : (m + 2) ∣ (j + 2) * (j + 1) := by
    have h := Nat.choose_succ_right_eq n j
    rw [show j + 1 = k - 1 by omega, show n - j = m + 2 by omega] at h
    exact ev (by omega) (by omega) (by omega) ⟨n.choose j * (m + 1), by
      rw [show j + 2 = k by omega, show j + 1 = k - 1 by omega, ← mul_assoc, I2, mul_right_comm, h]; ring⟩
  have F4 : (m + j + 1) ∣ (j + 2) * (j + 1) := by
    have h := Nat.add_one_mul_choose_eq (n - 2) j
    rw [show n - 2 + 1 = m + j + 1 by omega, show j + 1 = k - 1 by omega] at h
    exact ev (by omega) (by omega) (by omega) ⟨n * (n - 2).choose j, by
      rw [show j + 2 = k by omega, show j + 1 = k - 1 by omega, ← mul_assoc, ← I1,
        show n - 1 = m + j + 1 by omega, mul_assoc, ← h]; ring⟩
  obtain ⟨s, hs⟩ := F2
  rcases s with _ | _ | t
  · simp at hs; omega
  · have hm' : m = j + 3 := by simpa using hs
    have h12 : (j + 5) ∣ 12 := (Nat.dvd_add_right (dvd_mul_right (j + 5) j)).mp <| by
      rw [show (j + 5) * j + 12 = (j + 2) * (j + 1) + (j + 5) * 2 by ring]
      exact (by rwa [hm'] at F3 : (j + 5) ∣ (j + 2) * (j + 1)).add (dvd_mul_right _ _)
    have hj_def : k = j + 2 := by omega
    have hj7 : j ≤ 7 := by have := Nat.le_of_dvd (by decide) h12; omega
    interval_cases j <;> try norm_num at h12
    · exact h₃ (Prod.ext (by omega) (by omega))
    · have hnk : n = 19 ∧ k = 9 := by omega
      exact absurd (hA 2 Nat.prime_two (by change 2 ∣ n.choose k; rw [hnk.1, hnk.2]; decide)) (by omega)
  · let D := (j + 3) * (t + 2) + j + 1
    have hDF : D ∣ (j + 2) * (j + 1) := by rwa [show m + j + 1 = D by dsimp [D]; rw [hs]] at F4
    have hle : D ≤ (j + 2) * (j + 1) := Nat.le_of_dvd (by positivity) hDF
    have hjt : t + 1 ≤ j := by
      by_contra h; have := Nat.mul_le_mul_left (j + 3) (show j + 2 ≤ t + 2 by omega)
      dsimp [D] at hle; nlinarith
    obtain ⟨c, hc⟩ : D ∣ 2 * (t + 2) * (t + 1) := (Nat.dvd_add_right (dvd_mul_right D _)).mp <| by
      rw [show D * ((t + 3) * j + 2) + 2 * (t + 2) * (t + 1) = (t + 3) ^ 2 * ((j + 2) * (j + 1)) by
        dsimp [D]; ring]
      exact hDF.mul_left _
    have hc1 : c = 1 := by
      rcases c with _ | _ | c
      · simp at hc
      · rfl
      · have := Nat.mul_le_mul_left D (show 2 ≤ c + 2 by omega)
        have := Nat.mul_le_mul_right (t + 2) (show t + 4 ≤ j + 3 by omega)
        dsimp [D] at *; nlinarith
    have h6 : (t + 3) ∣ 6 := (Nat.dvd_add_right (dvd_mul_right (t + 3) (2 * t))).mp
      ⟨j + 3, by dsimp [D] at hc; rw [hc1, mul_one] at hc; nlinarith⟩
    have ht : t ≤ 3 := by have := Nat.le_of_dvd (by decide) h6; omega
    have := Nat.mul_le_mul_left (t + 3) (show t + 1 ≤ 4 by omega)
    dsimp [D] at hle hc; rw [hc1, mul_one] at hc; nlinarith

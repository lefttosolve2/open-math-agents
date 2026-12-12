import OMAStatements.S_oeis_a357579

-- Reduction oeis-a357579.R1 of the greedy sequence avoiding perfect-power block sums.
-- Credit: @para1lel

namespace OMA.R_oeis_a357579_R1

open OMA.S_oeis_a357579
open scoped Classical

private theorem not_isPow_of_dvd_of_sq_not_dvd {p n : ℕ} (hp : p.Prime)
    (hd : p ∣ n) (hs : ¬ p ^ 2 ∣ n) : ¬ IsPow n := by
  rintro ⟨b, e, he, rfl⟩
  exact hs ((pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) 2).trans (pow_dvd_pow b he))

private theorem shift_residue {a M t d : ℕ} (hd : d ∣ M) : M * t + a ≡ a [MOD d] := by
  have h : M * t ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd t)
  simpa using h.add_right a

/-- Give each prescribed shift valuation one at its own prime, in one residue class. -/
private theorem extension_residue (shifts : List ℕ) :
    ∃ M r : ℕ, 0 < M ∧ ∀ n : ℕ, n ≡ r [MOD M] → ∀ c ∈ shifts, ¬ IsPow (n + c) := by
  induction shifts with
  | nil => exact ⟨1, 0, by omega, by simp⟩
  | cons c shifts ih =>
    obtain ⟨M, r, hM, hres⟩ := ih
    obtain ⟨p, hpBound, hp⟩ := Nat.exists_infinite_primes (M + c + 1)
    have hc : c ≤ p := by omega
    have hcop : M.Coprime (p ^ 2) := hp.coprime_pow_of_not_dvd fun hd => by
      have := Nat.le_of_dvd hM hd
      omega
    let s := Nat.chineseRemainder hcop r (p - c)
    refine ⟨M * p ^ 2, s.val, Nat.mul_pos hM (pow_pos hp.pos 2), ?_⟩
    intro n hn x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have hm : n + x ≡ p [MOD p ^ 2] := by
        have h := ((hn.of_dvd (dvd_mul_left (p ^ 2) M)).trans s.property.2).add_right x
        rwa [Nat.sub_add_cancel hc] at h
      have hd : p ∣ n + x := by
        have h := hm.of_dvd (pow_dvd_pow p (show 1 ≤ 2 by omega))
        rw [pow_one] at h
        exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
      apply not_isPow_of_dvd_of_sq_not_dvd hp hd
      intro hs
      have hpd : p ^ 2 ∣ p := Nat.modEq_zero_iff_dvd.mp
        (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr hs))
      have hle := Nat.le_of_dvd hp.pos hpd
      nlinarith [hp.two_le]
    · exact hres n ((hn.of_dvd (dvd_mul_right M (p ^ 2))).trans s.property.1) x hx

private theorem next_valid (l : List ℕ) :
    next l ∉ l ∧ ∀ k ≤ l.length, ¬ IsPow (next l + (l.take k).sum) := by
  let shifts := (List.range (l.length + 1)).map fun k => (l.take k).sum
  obtain ⟨M, r, hM, hres⟩ := extension_residue shifts
  let n := M * (l.sum + 1) + r
  have hn : l.sum < n := by
    have h := Nat.le_mul_of_pos_left (l.sum + 1) hM
    dsimp [n]
    omega
  have hnot : n ∉ l := fun h => (not_le_of_gt hn) (List.le_sum_of_mem h)
  have hok (k : ℕ) (hk : k ≤ l.length) : ¬ IsPow (n + (l.take k).sum) :=
    hres n (shift_residue (d := M) dvd_rfl) _
      (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)
  have hnonempty : {m : ℕ | m ∉ l ∧ ∀ k ≤ l.length, ¬ IsPow (m + (l.take k).sum)}.Nonempty :=
    ⟨n, hnot, hok⟩
  exact Nat.sInf_mem hnonempty

private theorem mem_terms_of_le {x i j : ℕ} (hij : i ≤ j) (hx : x ∈ terms i) : x ∈ terms j := by
  induction j with
  | zero => simpa [show i = 0 by omega] using hx
  | succ j ih =>
    by_cases h : i ≤ j
    · exact List.mem_cons_of_mem _ (ih h)
    · simpa [show i = j + 1 by omega] using hx

private theorem stage_injective : Function.Injective (fun n => next (terms n)) := by
  have hlt (i j : ℕ) (hij : i < j) : next (terms i) ≠ next (terms j) := by
    intro he
    apply (next_valid (terms j)).1
    rw [← he]
    exact mem_terms_of_le (i := i + 1) (by omega) (List.mem_cons_self)
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (hlt i j h he).elim
  · exact h
  · exact (hlt j i h he.symm).elim

private theorem a_succ_eq (n : ℕ) : a (n + 1) = next (terms n) := by
  simp [a, terms]

/-- For each candidate, stages avoiding square obstructions have positive upper density. -/
def H1 : Prop :=
  ∀ m : ℕ, ¬ IsPow m → ∃ q : ℕ, 0 < q ∧
    ∀ L : ℕ, ∃ N : ℕ, L < N ∧ N ≤ q * ((Finset.range N).filter fun n =>
      ∀ k ≤ (terms n).length, ∀ b : ℕ, m + ((terms n).take k).sum ≠ b ^ 2).card

/-- For each candidate, stages obstructed by higher powers have density zero. -/
def H2 : Prop :=
  ∀ m : ℕ, ¬ IsPow m → ∀ q : ℕ, 0 < q → ∃ L : ℕ,
    ∀ N : ℕ, L ≤ N → q * ((Finset.range N).filter fun n =>
      ∃ k ≤ (terms n).length, ∃ b e : ℕ, 3 ≤ e ∧ m + ((terms n).take k).sum = b ^ e).card < N

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357579.main := by
  intro h1 h2 m hm
  by_contra hmissing
  have hne (n : ℕ) : next (terms n) ≠ m := by
    intro he
    exact hmissing ⟨n + 1, by omega, (a_succ_eq n).trans he⟩
  have hnot (n : ℕ) : m ∉ terms n := by
    induction n with
    | zero => simp [terms]
    | succ n ih => simpa [terms, List.mem_cons, Ne.symm (hne n)] using ih
  obtain ⟨q, hq, hSq⟩ := h1 m hm
  obtain ⟨L, hHigher⟩ := h2 m hm (2 * q) (by omega)
  obtain ⟨N, hN, hSqN⟩ := hSq (L + (2 * q) * m)
  let S := (Finset.range N).filter fun n =>
    ∀ k ≤ (terms n).length, ∀ b : ℕ, m + ((terms n).take k).sum ≠ b ^ 2
  let B := (Finset.range N).filter fun n =>
    ∃ k ≤ (terms n).length, ∃ b e : ℕ, 3 ≤ e ∧ m + ((terms n).take k).sum = b ^ e
  let P := (Finset.range N).filter fun n => next (terms n) < m
  have hP : P.card ≤ m := by
    rw [← Finset.card_image_of_injective P stage_injective, ← Finset.card_range m]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
  have hcover : S ⊆ B ∪ P := by
    intro n hn
    obtain ⟨hnR, hs⟩ := Finset.mem_filter.mp hn
    by_cases hb : n ∈ B
    · exact Finset.mem_union_left _ hb
    have hle : next (terms n) ≤ m := by
      apply Nat.sInf_le
      refine ⟨hnot n, ?_⟩
      intro k hk
      rintro ⟨b, e, he, heq⟩
      by_cases h : e = 2
      · exact hs k hk b (h ▸ heq)
      · exact hb (Finset.mem_filter.mpr ⟨hnR, k, hk, b, e, by omega, heq⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnR, lt_of_le_of_ne hle (hne n)⟩)
  have hcard : S.card ≤ B.card + m :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le B P).trans (Nat.add_le_add_left hP _))
  have hBN : (2 * q) * B.card < N := hHigher N (by omega)
  have hmN : (2 * q) * m < N := by omega
  have hscaled := Nat.mul_le_mul_left (2 * q) hcard
  rw [Nat.mul_add] at hscaled
  have hSqScaled : 2 * N ≤ (2 * q) * S.card := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 hSqN
  omega

end OMA.R_oeis_a357579_R1

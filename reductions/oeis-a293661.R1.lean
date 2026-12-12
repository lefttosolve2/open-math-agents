import OMAStatements.S_oeis_a293661

-- Reduction oeis-a293661.R1 of A293661: Base-8 circular primes that are not base-8 repunits.
-- Credit: @para1lel
-- A repeated block factors the octal value. Divisibility by 2, 3 and 7
-- screens the remaining cyclic words before testing their rotations for primality.

namespace OMA.R_oeis_a293661_R1

open OMA.S_oeis_a293661

private theorem rotate_head {w : List ℕ} {i : ℕ} (hi : i < w.length) :
    w.rotate i = w[i] :: (w.drop (i + 1) ++ w.take i) := by
  rw [List.rotate_eq_drop_append_take hi.le, List.drop_eq_getElem_cons hi]
  rfl

private theorem sum_pos {w : List ℕ} (h : ∀ d ∈ w, 0 < d) (hne : w ≠ []) :
    0 < w.sum := by
  obtain ⟨d, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hd := h d List.mem_cons_self
  simp only [List.sum_cons]
  omega

private theorem odd_digits {n : ℕ} (hp : IsCircularPrime n)
    (hlen : 2 ≤ (Nat.digits 8 n).length) :
    ∀ d ∈ Nat.digits 8 n, d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 := by
  let w := Nat.digits 8 n
  have noZero : 0 ∉ w := by
    intro hz
    obtain ⟨i, hi, hd⟩ := List.getElem_of_mem hz
    have h := hp i
    change (Nat.ofDigits 8 (w.rotate i)).Prime at h
    rw [rotate_head hi, hd, Nat.ofDigits_cons, zero_add] at h
    have := h.eq_two_or_odd
    change Nat.Prime (8 * Nat.ofDigits 8 _) at h
    omega
  intro d hd
  obtain ⟨i, hi, hv⟩ := List.getElem_of_mem hd
  let tail := w.drop (i + 1) ++ w.take i
  have hr : w.rotate i = d :: tail := (rotate_head hi).trans (by rw [hv])
  have htail : tail ≠ [] := by
    intro hz
    have hh := congrArg List.length hr
    simp only [hz, List.length_rotate, List.length_cons, List.length_nil] at hh
    change 2 ≤ w.length at hlen
    omega
  have htPos : 0 < tail.sum := sum_pos (fun e he => by
    have he' : e ∈ w.rotate i := hr.symm ▸ List.mem_cons_of_mem d he
    exact Nat.pos_of_ne_zero fun h => noZero (h ▸ List.mem_rotate.mp he')) htail
  have ht := Nat.sum_le_ofDigits (p := 8) tail (by decide)
  have h := hp i
  change (Nat.ofDigits 8 (w.rotate i)).Prime at h
  rw [hr, Nat.ofDigits_cons] at h
  have hpar := h.eq_two_or_odd
  have hdlt : d < 8 := Nat.digits_lt_base (by decide) hd
  omega

private theorem dvd_repeated (w : List ℕ) (r : ℕ) :
    Nat.ofDigits 8 w ∣ Nat.ofDigits 8 (List.replicate r w).flatten := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [List.replicate_succ, List.flatten_cons, Nat.ofDigits_append]
      exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right ih _)

private theorem no_repeat {n : ℕ} (hp : n.Prime) (hne : ¬ HasEqualDigits n)
    (hd : ∀ d ∈ Nat.digits 8 n, d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7)
    (w : List ℕ) (r : ℕ) (hr : 2 ≤ r) :
    Nat.digits 8 n ≠ (List.replicate r w).flatten := by
  intro hrep
  have memWord {d : ℕ} (hm : d ∈ Nat.digits 8 n) : d ∈ w := by
    rw [hrep, List.mem_flatten] at hm
    obtain ⟨u, hu, hm⟩ := hm
    rwa [List.eq_of_mem_replicate hu] at hm
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  have hPos (d : ℕ) (hm : d ∈ w) : 0 < d := by
    have hw : w ∈ List.replicate (k + 2) w := by simp
    have he : d ∈ Nat.digits 8 n := hrep.symm ▸ List.mem_flatten.mpr ⟨w, hw, hm⟩
    rcases hd d he with h | h | h | h <;> omega
  have hsum : 1 < w.sum := by
    cases w with
    | nil => exact False.elim (hne (fun _ he => by simpa using memWord he))
    | cons x t =>
        cases t with
        | nil =>
            exfalso
            exact hne (fun _ he _ hf => (List.mem_singleton.mp (memWord he)).trans
              (List.mem_singleton.mp (memWord hf)).symm)
        | cons y t =>
            have hx := hPos x List.mem_cons_self
            have hy := hPos y (by simp)
            simp only [List.sum_cons]
            omega
  have hv := Nat.sum_le_ofDigits (p := 8) w (by decide)
  have hdiv := dvd_repeated w (k + 2)
  rw [← hrep, Nat.ofDigits_digits] at hdiv
  have hval := hp.eq_one_or_self_of_dvd _ hdiv
  have htail : 0 < Nat.ofDigits 8 (List.replicate (k + 1) w).flatten := by
    rw [List.replicate_succ, List.flatten_cons, Nat.ofDigits_append]
    omega
  have heq := congrArg (Nat.ofDigits (8 : ℕ)) hrep
  rw [Nat.ofDigits_digits, List.replicate_succ, List.flatten_cons, Nat.ofDigits_append] at heq
  have hmul : 0 < 8 ^ w.length * Nat.ofDigits 8 (List.replicate (k + 1) w).flatten :=
    Nat.mul_pos (Nat.pow_pos (by decide : 0 < 8)) htail
  omega

private theorem screened {n : ℕ} (hp : IsCircularPrime n) (hne : ¬ HasEqualDigits n)
    (hn : 8 ≤ n) :
    (∀ d ∈ Nat.digits 8 n, d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7) ∧
    (Nat.digits 8 n).sum % 7 ≠ 0 ∧
    (∀ block : List ℕ, ∀ r : ℕ, 2 ≤ r →
      Nat.digits 8 n ≠ (List.replicate r block).flatten) ∧
    (∀ i : ℕ, Nat.ofDigits 2 ((Nat.digits 8 n).rotate i) % 3 ≠ 0) := by
  let w := Nat.digits 8 n
  have hnPrime : n.Prime := by
    have h := hp 0
    rwa [List.rotate_zero, Nat.ofDigits_digits] at h
  have hlen : 2 ≤ w.length := by
    by_contra! h
    have := (Nat.digits_length_le_iff (by decide : 1 < 8) n).mp (show w.length ≤ 1 by omega)
    norm_num at this
    omega
  have hodd := odd_digits hp hlen
  refine ⟨hodd, ?_, no_repeat hnPrime hne hodd, ?_⟩
  · intro hz
    have eq := Nat.ofDigits_mod 8 7 w
    rw [show 8 % 7 = 1 by decide, Nat.ofDigits_one] at eq
    rw [show w = Nat.digits 8 n from rfl, Nat.ofDigits_digits] at eq
    have := hnPrime.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero (eq.trans hz))
    omega
  · intro i hz
    have bounds : ∀ d ∈ w.rotate i, 0 < d := by
      intro d hd
      rcases hodd d (List.mem_rotate.mp hd) with h | h | h | h <;> omega
    have hlen' : 2 ≤ (w.rotate i).length := by simpa using hlen
    obtain ⟨d, t, ht⟩ := List.exists_cons_of_ne_nil (show w.rotate i ≠ [] by
      intro hh; simp [hh] at hlen')
    have htPos : 0 < t.sum := sum_pos (fun e he => bounds e (ht.symm ▸ List.mem_cons_of_mem d he))
      (by intro hh; simp [ht, hh] at hlen')
    have ht' := Nat.sum_le_ofDigits (p := 8) t (by decide)
    have hlarge : 3 < Nat.ofDigits 8 (w.rotate i) := by
      rw [ht, Nat.ofDigits_cons]
      omega
    have eq := Nat.ofDigits_mod 8 3 (w.rotate i)
    have hf : Nat.ofDigits 8 (w.rotate i) % 3 = 0 := eq.trans hz
    rcases (hp i).eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hf) with he | he
    · norm_num at he
    · exact (Nat.ne_of_lt hlarge) he

/-- Long even-length words passing the digit and modular filters have a nonprime rotation. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ w : List ℕ, B < w.length → Even w.length →
    (∀ d ∈ w, d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7) → w.sum % 7 ≠ 0 →
    (∀ block : List ℕ, ∀ r : ℕ, 2 ≤ r → w ≠ (List.replicate r block).flatten) →
    Nat.ofDigits 2 w % 3 ≠ 0 → ∃ i : ℕ, ¬ (Nat.ofDigits 8 (w.rotate i)).Prime

/-- Long odd-length words passing the mod-3 test at every rotation, as well as the shared
digit and mod-7 filters, have a nonprime rotation. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ w : List ℕ, B < w.length → Odd w.length →
    (∀ d ∈ w, d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7) → w.sum % 7 ≠ 0 →
    (∀ block : List ℕ, ∀ r : ℕ, 2 ≤ r → w ≠ (List.replicate r block).flatten) →
    (∀ i : ℕ, Nat.ofDigits 2 (w.rotate i) % 3 ≠ 0) →
    ∃ i : ℕ, ¬ (Nat.ofDigits 8 (w.rotate i)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a293661.main := by
  rintro ⟨E, hE⟩ ⟨O, hO⟩
  apply (Set.finite_Iio (8 ^ (max 1 (max E O)))).subset
  intro n hn
  obtain ⟨hp, hne⟩ := hn
  apply (Nat.digits_length_le_iff (by decide : 1 < 8) n).mp
  by_cases hsmall : n < 8
  · exact ((Nat.digits_length_le_iff (by decide : 1 < 8) n).mpr (by simpa using hsmall)).trans
      (le_max_left _ _)
  obtain ⟨hd, hs, hrep, hr⟩ := screened hp hne (by omega)
  rcases Nat.even_or_odd (Nat.digits 8 n).length with he | ho
  · have hl : (Nat.digits 8 n).length ≤ E := by
      by_contra! h
      have hzero := hr 0
      rw [List.rotate_zero] at hzero
      obtain ⟨i, hi⟩ := hE _ h he hd hs hrep hzero
      exact hi (hp i)
    exact hl.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hl : (Nat.digits 8 n).length ≤ O := by
      by_contra! h
      obtain ⟨i, hi⟩ := hO _ h ho hd hs hrep hr
      exact hi (hp i)
    exact hl.trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_oeis_a293661_R1

import OMAReductions.R_mo_297783_R1_H1_R1_H1_R1

namespace Mo297783Three

open OMA.S_mo_297783

private theorem argmin_congr (l : List ℕ) {f g : ℕ → ℕ}
    (h : ∀ q ∈ l, f q = g q) : l.argmin f = l.argmin g := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton tl a ih =>
      have htl : ∀ q ∈ tl, f q = g q := fun q hq =>
        h q (List.mem_append_left _ hq)
      have ha := h a (List.mem_append_right _ (List.mem_singleton_self _))
      rw [List.argmin_concat, List.argmin_concat, ih htl]
      cases hb : tl.argmin g with
      | none => rfl
      | some b =>
          have hgb : b ∈ tl.argmin g := hb
          change (if f a < f b then some a else some b) =
            (if g a < g b then some a else some b)
          rw [show f b = g b from htl b (List.argmin_mem hgb), ha]

private theorem divisor_label_le {n q : ℕ} (hq : q ∈ primeDivisors n) : q ≤ n := by
  have hr := List.mem_range.mp (List.mem_filter.mp hq).1
  omega

private theorem select_le (f : ℕ → ℕ) (n : ℕ) : select f n ≤ n := by
  unfold select
  cases h : (primeDivisors n).argmin f with
  | none => simp
  | some q =>
      have hq : q ∈ (primeDivisors n).argmin f := h
      exact divisor_label_le (List.argmin_mem hq)

private def replay : ℕ → Array ℕ
  | 0 => Array.replicate 100 0
  | n + 1 =>
      let prior := replay n
      prior.set! (select (fun q => prior[q]!) n) n

private theorem replay_size (n : ℕ) : (replay n).size = 100 := by
  induction n with
  | zero => simp [replay]
  | succ n ih => simp [replay, Array.size_set!, ih]

private theorem replay_exact (n : ℕ) (hn : n ≤ 100) (q : ℕ) (hq : q < 100) :
    (replay n)[q]! = lastVisit n q := by
  induction n generalizing q with
  | zero =>
      rw [getElem!_pos _ _ (by simpa [replay_size] using hq)]
      simp [replay, lastVisit]
  | succ n ih =>
      have hselect : select (fun q => (replay n)[q]!) n = sieve n := by
        unfold sieve select
        rw [argmin_congr (primeDivisors n) (g := lastVisit n)
          (fun k hk => ih (by omega) k (by have := divisor_label_le hk; omega))]
      change ((replay n).set! (select (fun p => (replay n)[p]!) n) n)[q]! =
        if q = sieve n then n else lastVisit n q
      rw [hselect]
      by_cases he : q = sieve n
      · subst q
        rw [if_pos rfl, Array.getElem!_set!_self]
        have hle : sieve n ≤ n := select_le (lastVisit n) n
        rw [replay_size]
        omega
      · rw [if_neg he, Array.getElem!_set!_ne _ _ _ _ (Ne.symm he), ih (by omega) q hq]

private theorem replay_selection (n : ℕ) (hn : n < 100) :
    select (fun q => (replay n)[q]!) n = sieve n := by
  unfold sieve select
  rw [argmin_congr (primeDivisors n) (g := lastVisit n)
    (fun q hq => replay_exact n (by omega) q (by have := divisor_label_le hq; omega))]

private theorem visit27 : sieve 27 = 3 := by
  rw [← replay_selection 27 (by decide)]
  decide +kernel

private theorem visit36 : sieve 36 = 3 := by
  rw [← replay_selection 36 (by decide)]
  decide +kernel

private theorem visit48 : sieve 48 = 3 := by
  rw [← replay_selection 48 (by decide)]
  decide +kernel

private theorem visit63 : sieve 63 = 3 := by
  rw [← replay_selection 63 (by decide)]
  decide +kernel

private theorem visit81 : sieve 81 = 3 := by
  rw [← replay_selection 81 (by decide)]
  decide +kernel

private theorem visit96 : sieve 96 = 3 := by
  rw [← replay_selection 96 (by decide)]
  decide +kernel

private theorem bounded (p : ℕ) (hp : p ≤ 3 * (p.primeCounting + 1)) : p < 180 := by
  by_contra! h
  have hu := Nat.primeCounting_add_le (a := 30) (k := 30) (by decide) (by decide) (p - 30)
  have hπ : Nat.primeCounting 30 = 10 := by decide +kernel
  have hφ : Nat.totient 30 = 8 := by decide +kernel
  rw [show 30 + (p - 30) = p by omega, hπ, hφ] at hu
  omega

private theorem tighten {p b c : ℕ} (h : p ≤ 3 * (p.primeCounting + 1))
    (hb : p ≤ b) (hc : Nat.primeCounting b ≤ c) : p ≤ 3 * (c + 1) := by
  have hp := (Nat.monotone_primeCounting hb).trans hc
  omega

private theorem bounded48 (p : ℕ) (h : p ≤ 3 * (p.primeCounting + 1)) : p ≤ 48 := by
  have h180 : p ≤ 180 := (bounded p h).le
  have h126 : p ≤ 126 := tighten (c := 41) h h180 (by decide +kernel)
  have h93 : p ≤ 93 := tighten (c := 30) h h126 (by decide +kernel)
  have h75 : p ≤ 75 := tighten (c := 24) h h93 (by decide +kernel)
  have h66 : p ≤ 66 := tighten (c := 21) h h75 (by decide +kernel)
  have h57 : p ≤ 57 := tighten (c := 18) h h66 (by decide +kernel)
  have h51 : p ≤ 51 := tighten (c := 16) h h57 (by decide +kernel)
  exact tighten (c := 15) h h51 (by decide +kernel)

private theorem check_close :
    ∀ p : Fin 49, p.val.Prime → 8 ≤ p.val →
      p.val ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by
  decide +kernel

theorem exact_three : OMA.R_mo_297783_R1_H1_R1_H1_R1.H1 := by
  intro p hp h8 hclose
  have h := check_close ⟨p, Nat.lt_succ_of_le (bounded48 p hclose)⟩ hp h8
  change p ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨27, by decide, by decide, visit27⟩
  · exact ⟨27, by decide, by decide, visit27⟩
  · exact ⟨36, by decide, by decide, visit36⟩
  · exact ⟨48, by decide, by decide, visit48⟩
  · exact ⟨48, by decide, by decide, visit48⟩
  · exact ⟨63, by decide, by decide, visit63⟩
  · exact ⟨63, by decide, by decide, visit63⟩
  · exact ⟨81, by decide, by decide, visit81⟩
  · exact ⟨96, by decide, by decide, visit96⟩
  · exact ⟨96, by decide, by decide, visit96⟩
  · exact ⟨96, by decide, by decide, visit96⟩

end Mo297783Three

theorem OMA.solution : OMA.R_mo_297783_R1_H1_R1_H1_R1.H1 :=
  Mo297783Three.exact_three

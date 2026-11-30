import FormalConjectures.OEIS.«260194»

/-!
Disproof of OEIS A260194 via a finite modular certificate: starting from any `(x, 1, 1)` with `x > 0`,
within 36 steps the sequence returns to `(x', 1, 1)` without ever taking a jump larger than 89.
-/

section
open OeisA260194

private abbrev T3 := ℕ × ℕ × ℕ

private def nxt : T3 → T3
  | (x, d, e) => let g := Nat.gcd x (d + e); (x + g, g, d)

private def Good (s : T3) : Prop :=
  ∃ k, (nxt^[k] s).2 = (1, 1) ∧ ∀ j ≤ k, (nxt^[j] s).2.1 ≤ 89

private def Holds (x : ℕ) (hs : List T3) : Prop :=
  ∀ s ∈ hs, Nat.gcd (x + s.1) s.2.1 = s.2.2

private def bad (hs : List T3) (m : ℕ) : Bool :=
  0 < m && (List.range m).all fun r => !(hs.all fun s =>
    Nat.gcd (r + s.1) (Nat.gcd m s.2.1) == Nat.gcd s.2.2 m)

private def ms : List ℕ := [8,9,5,7,3,27,4,32,11,13,16,25,64,17,19,23,49,31,2,29]

private def chk : ℕ → ℕ → ℕ → ℕ → List T3 → Bool
  | 0, _, d, e, hs => d == 1 && e == 1 || ms.any (bad hs)
  | n + 1, o, d, e, hs => d == 1 && e == 1 || ms.any (bad hs) ||
    d ≤ 89 && ((List.range' 1 (d + e)).filter (fun f => (d + e) % f == 0)).all
      fun f => chk n (o + f) f d ((o, d + e, f) :: hs)

private lemma bad_false {m x : ℕ} {hs : List T3} (hb : bad hs m = true) (h : Holds x hs) : False := by
  simp only [bad, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_true', Bool.eq_false_iff] at hb
  refine hb.2 (x % m) (Nat.mod_lt _ hb.1) (List.all_eq_true.mpr fun s hm => beq_iff_eq.mpr ?_)
  have gm (u v : ℕ) : Nat.gcd u v = Nat.gcd (u % v) v := by rw [Nat.gcd_comm, Nat.gcd_rec]
  rw [gm, Nat.add_mod (x % m), Nat.mod_mod_of_dvd x (Nat.gcd_dvd_left m s.2.1),
    ← Nat.add_mod, ← gm, Nat.gcd_comm m s.2.1, ← Nat.gcd_assoc, h s hm]

private lemma chk_ok (n o d e x : ℕ) (hs : List T3) (hx : 0 < x) (hd : 0 < d) (h : Holds x hs)
    (hc : chk n o d e hs = true) : Good (x + o, d, e) := by
  have g1 (u : ℕ) : Good (u, 1, 1) := ⟨0, rfl, fun j hj => by rw [Nat.le_zero.mp hj]; exact (by decide : 1 ≤ 89)⟩
  induction n generalizing o d e hs with
  | zero =>
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
    rcases hc with ⟨rfl, rfl⟩ | ⟨_, -, hm⟩
    · exact g1 _
    · exact (bad_false hm h).elim
  | succ n ih =>
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_filter, List.mem_range'_1] at hc
    rcases hc with (⟨rfl, rfl⟩ | ⟨_, -, hm⟩) | ⟨hbd, hcs⟩
    · exact g1 _
    · exact (bad_false hm h).elim
    · let f := Nat.gcd (x + o) (d + e)
      have hf : 0 < f := Nat.gcd_pos_of_pos_left _ (by omega)
      have hfl : f ≤ d + e := Nat.gcd_le_right _ (by omega)
      obtain ⟨k, hke, hkb⟩ := ih (o + f) f d ((o, d + e, f) :: hs) hf
        (fun s hm => by rcases List.mem_cons.mp hm with rfl | ht; rfl; exact h s ht)
        (hcs f ⟨⟨by omega, by omega⟩, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)⟩)
      refine ⟨k + 1, by simpa only [Function.iterate_succ_apply, nxt, Nat.add_assoc] using hke, fun j hj => ?_⟩
      cases j with
      | zero => exact hbd
      | succ j => simpa only [Function.iterate_succ_apply, nxt, Nat.add_assoc] using hkb j (by omega)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private theorem tree_ok : chk 35 2 2 1 [(0, 2, 2)] = true := by decide +kernel

private lemma all_good (n x : ℕ) (hx : 0 < x) : (nxt^[n] (x, 1, 1)).2.1 ≤ 89 := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases n with
    | zero => exact (by decide : 1 ≤ 89)
    | succ n =>
      have hstep : Good (nxt (x, 1, 1)) := by
        rcases Nat.mod_two_eq_zero_or_one x with h | h
        · have h2 : Nat.gcd x 2 = 2 := by rw [Nat.gcd_comm, Nat.gcd_rec, h]; decide
          simpa [nxt, h2] using chk_ok 35 2 2 1 x [(0, 2, 2)] hx (by decide)
            (fun s hm => by rw [List.mem_singleton.mp hm]; simpa using h2) tree_ok
        · have h1 : Nat.gcd x 2 = 1 := by rw [Nat.gcd_comm, Nat.gcd_rec, h]; decide
          exact ⟨0, by simp [nxt, h1], fun j hj => by rw [Nat.le_zero.mp hj]; simp [nxt, h1]⟩
      obtain ⟨k, hk, hb⟩ := hstep
      rw [Function.iterate_succ_apply]
      by_cases hnk : n ≤ k
      · exact hb n hnk
      · have hp : 0 < (nxt^[k] (nxt (x, 1, 1))).1 := by
          have : ∀ j (s : T3), 0 < s.1 → 0 < (nxt^[j] s).1 := fun j => by
            induction j with
            | zero => intro _ h; exact h
            | succ j ihj => intro s h; exact ihj _ (by cases s; dsimp [nxt]; omega)
          exact this k _ (by dsimp [nxt]; omega)
        have hr : nxt^[k] (nxt (x, 1, 1)) = ((nxt^[k] (nxt (x, 1, 1))).1, 1, 1) := Prod.ext rfl hk
        rw [show n = (n - k) + k by omega, Function.iterate_add_apply, hr]
        exact ih (n - k) (by omega) _ hp

private lemma seq_match (n : ℕ) :
    let s := nxt^[n] (3, 1, 1)
    s.1 = a (n + 4) ∧ a (n + 4) = a (n + 3) + s.2.1 ∧ a (n + 3) = a (n + 2) + s.2.2 := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hx, hd, he⟩ := ih
    rw [Function.iterate_succ_apply']
    rcases h : nxt^[n] (3, 1, 1) with ⟨x, d, e⟩
    rw [h] at hx hd he; dsimp only at hx hd he
    have hj : Nat.gcd x (d + e) = Nat.gcd (a (n + 4)) (a (n + 2)) := by
      rw [hx, show a (n + 4) = a (n + 2) + (d + e) by omega,
        Nat.gcd_add_self_left, Nat.add_comm (a (n + 2)), Nat.gcd_add_self_left, Nat.gcd_comm]
    exact ⟨by simp only [nxt]; rw [hj, hx]; rfl, by simp only [nxt]; rw [hj]; rfl, hd⟩

theorem OMA.disproof : ¬ (type_of% @OeisA260194.conjecture) := by
  intro h
  obtain ⟨n, hn⟩ := h 90 (by decide)
  by_cases hsm : n < 3
  · interval_cases n <;> norm_num [a] at hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have := (seq_match k).2.1
  have := all_good k 3 (by decide)
  change a (k + 4) = a (k + 3) + 90 at hn
  omega

end

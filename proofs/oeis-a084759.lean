import OMAStatements.S_oeis_a084759

open OMA.S_oeis_a084759 Finset Filter

private noncomputable def g (n : ℕ) := a (n + 1) - a n
private def S (n : ℕ) : Set ℕ := {m | IsComposite m ∧ a n < m ∧ ∀ i < n, m - a n ≠ g i}

private lemma av (n : ℕ) : (S n).Nonempty := by
  let b := (range n).sup g; let m := 2 * (a n + b + 2)
  refine ⟨m, ⟨by omega, fun hp => by have := hp.eq_one_or_self_of_dvd 2 ⟨_, rfl⟩; omega⟩,
    by dsimp [m]; omega, fun i hi => by have := le_sup (f := g) (mem_range.mpr hi); dsimp [m]; omega⟩

private lemma ch (n : ℕ) : a (n + 1) ∈ S n := by rw [a]; exact Nat.sInf_mem (av n)
private lemma inc : StrictMono a := strictMono_nat_of_lt_succ fun n => (ch n).2.1
private lemma lg (n : ℕ) : 4 ≤ a n := by simpa [a] using inc.monotone (Nat.zero_le n)

private lemma ug : Function.Injective g := fun i j h => by
  rcases lt_trichotomy i j with t | rfl | t
  · exact ((ch j).2.2 i t h.symm).elim
  · rfl
  · exact ((ch i).2.2 j t h).elim

private lemma mp {r : ℕ} (hr : 0 < r) (ms : ∀ n, g n ≠ r) : ∀ᶠ n in atTop, (a n + r).Prime := by
  filter_upwards [(tendsto_atTop.mp ug.nat_tendsto_atTop) (r + 1)] with n hn
  by_contra hp
  have le := csInf_le (OrderBot.bddBelow _) (show a n + r ∈ S n from
    ⟨⟨by have := lg n; omega, hp⟩, by omega, fun i _ => by simpa using (ms i).symm⟩)
  rw [show sInf (S n) = a (n + 1) by rw [a]; rfl] at le
  unfold g at hn; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a084759.main := fun r hr => by
  by_contra! ms
  obtain ⟨N, af⟩ := eventually_atTop.mp (mp hr fun n => ms (n + 1) (by omega))
  have par (n) (hn : N ≤ n) : (a n + r) % 2 = 1 :=
    (af n hn).mod_two_eq_one_iff_ne_two.mpr (by have := lg n; omega)
  have ge (n) (hn : N ≤ n) : g n % 2 = 0 := by
    have := par n hn; have := par (n + 1) (by omega); have := inc (Nat.lt_succ_self n); unfold g; omega
  let B := (range N).sup g; let d := 2 * B + 1
  have mo (s) (hs : B < s) (od : s % 2 = 1) (n) : g n ≠ s := by
    by_cases hn : n < N
    · have := le_sup (f := g) (mem_range.mpr hn); omega
    · have := ge n (by omega); omega
  obtain ⟨n, h0, h2, h4⟩ := ((mp (by omega) (mo d (by dsimp [d]; omega) (by dsimp [d]; omega))).and
    ((mp (by omega) (mo (d + 2) (by dsimp [d]; omega) (by dsimp [d]; omega))).and
     (mp (by omega) (mo (d + 4) (by dsimp [d]; omega) (by dsimp [d]; omega))))).exists
  have av3 (p : ℕ) (hp : p.Prime) (h3 : 3 < p) : p % 3 ≠ 0 := fun h => by
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h); omega
  have := lg n
  have := av3 _ h0 (by omega); have := av3 _ h2 (by omega); have := av3 _ h4 (by omega); omega

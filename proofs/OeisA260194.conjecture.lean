import FormalConjectures.OEIS.«260194»

/-!
Disproof of OEIS A260194 via a finite modular certificate: starting from any `(x, 1, 1)`,
within 36 steps the sequence returns to `(x', 1, 1)` without ever taking a jump larger than 89.
-/

private abbrev Step := ℕ × ℕ × ℕ

private def next : Step → Step
  | (x, d, e) => let g := Nat.gcd x (d + e); (x + g, g, d)

private def run : ℕ → Step → Step
  | 0, s => s
  | n + 1, s => run n (next s)

private lemma run_add (i j : ℕ) (s : Step) : run (i + j) s = run j (run i s) := by
  induction i generalizing s with
  | zero => simp [run]
  | succ i ih => rw [Nat.succ_add, run, run, ih]

private def Good (s : Step) : Prop :=
  ∃ k y, run k s = (y, 1, 1) ∧ ∀ j ≤ k, (run j s).2.1 ≤ 89

private def Holds (x : ℕ) (hs : List Step) : Prop :=
  ∀ s ∈ hs, Nat.gcd (x + s.1) s.2.1 = s.2.2

private def compatible (m r : ℕ) (s : Step) : Bool :=
  Nat.gcd (r + s.1) (Nat.gcd m s.2.1) == Nat.gcd s.2.2 m

private def impossible (m : ℕ) (hs : List Step) : Bool :=
  0 < m && (List.range m).all fun r => !(hs.all (compatible m r))

private def ms : List ℕ := [8,9,5,7,3,27,4,32,11,13,16,25,64,17,19,23,49,31,2,29]

private def chk : ℕ → ℕ → ℕ → ℕ → List Step → Bool
  | 0, _, _, _, _ => false
  | n + 1, o, d, e, hs => d == 1 && e == 1 || ms.any (impossible · hs) ||
    d ≤ 89 && ((List.range' 1 (d + e)).filter (fun f => (d + e) % f == 0)).all
      fun f => chk n (o + f) f d ((o, d + e, f) :: hs)

private lemma impossible_false {m x : ℕ} {hs : List Step}
    (hb : impossible m hs = true) (h : Holds x hs) : False := by
  simp only [impossible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_true', Bool.eq_false_iff] at hb
  refine hb.2 (x % m) (Nat.mod_lt _ hb.1) (List.all_eq_true.mpr fun s hm => ?_)
  simp only [compatible, beq_iff_eq]
  rw [(((Nat.mod_modEq x m).of_dvd (Nat.gcd_dvd_left m s.2.1)).add_right _).gcd_eq,
    Nat.gcd_comm m s.2.1, ← Nat.gcd_assoc, h s hm]

private lemma chk_correct (n o d e x : ℕ) (hs : List Step)
    (hd : 0 < d + e) (h : Holds x hs)
    (hc : chk n o d e hs = true) : Good (x + o, d, e) := by
  induction n generalizing o d e hs with
  | zero => simp [chk] at hc
  | succ n ih =>
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_filter, List.mem_range'_1] at hc
    rcases hc with (⟨rfl, rfl⟩ | ⟨_, -, hm⟩) | ⟨hbd, hcs⟩
    · exact ⟨0, _, rfl, by simp [run]⟩
    · exact (impossible_false hm h).elim
    · let f := Nat.gcd (x + o) (d + e)
      have hf : 0 < f := Nat.gcd_pos_of_pos_right _ hd
      have hfl : f ≤ d + e := Nat.gcd_le_right _ hd
      obtain ⟨k, y, hke, hkb⟩ := ih (o + f) f d ((o, d + e, f) :: hs) (by omega)
        (List.forall_mem_cons.2 ⟨rfl, h⟩)
        (hcs f ⟨⟨hf, by omega⟩, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)⟩)
      refine ⟨k + 1, y, ?_, fun j hj => ?_⟩
      · simpa only [run, next, Nat.add_assoc] using hke
      · cases j with
        | zero => exact hbd
        | succ j => simpa only [run, next, Nat.add_assoc] using hkb j (by omega)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private theorem tree_checked : ∀ g ≤ 2, chk 36 g g 1 [(0, 2, g)] = true := by decide +kernel

private lemma all_good (n x : ℕ) : (run n (x, 1, 1)).2.1 ≤ 89 := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rcases n with _ | n
    · simp [run]
    obtain ⟨k, y, hk, hb⟩ : Good (next (x, 1, 1)) := by
      simpa [next] using chk_correct 36 _ _ 1 x [(0, 2, _)] (Nat.succ_pos _)
        (by simp [Holds]) (tree_checked _ (Nat.gcd_le_right x two_pos))
    change (run n (next (x, 1, 1))).2.1 ≤ 89
    by_cases hnk : n ≤ k
    · exact hb n hnk
    rw [show n = k + (n - k) by omega, run_add, hk]
    exact ih (n - k) (by omega) y

private lemma seq_match (n : ℕ) :
    let s := run n (3, 1, 1)
    s.1 = OeisA260194.a (n + 4) ∧
    OeisA260194.a (n + 4) = OeisA260194.a (n + 3) + s.2.1 ∧
    OeisA260194.a (n + 3) = OeisA260194.a (n + 2) + s.2.2 := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hx, hd, he⟩ := ih
    dsimp only at hx hd he ⊢
    rw [run_add]
    rcases h : run n (3, 1, 1) with ⟨x, d, e⟩
    rw [h] at hx hd he
    dsimp only at hx hd he
    have hj : Nat.gcd x (d + e) = Nat.gcd (OeisA260194.a (n + 4)) (OeisA260194.a (n + 2)) := by
      rw [hx, show OeisA260194.a (n + 4) = OeisA260194.a (n + 2) + (d + e) by omega,
        Nat.gcd_add_self_left, Nat.add_comm (OeisA260194.a (n + 2)), Nat.gcd_add_self_left,
        Nat.gcd_comm]
    exact ⟨by simp only [run, next]; rw [hj, hx]; rfl, by simp only [run, next]; rw [hj]; rfl, hd⟩

theorem OMA.disproof : ¬ (type_of% @OeisA260194.conjecture) := by
  intro h
  obtain ⟨_ | _ | _ | k, hn⟩ := h 90 (by decide)
  iterate 3 norm_num [OeisA260194.a] at hn
  have := (seq_match k).2.1
  have := all_good k 3
  change OeisA260194.a (k + 4) = OeisA260194.a (k + 3) + 90 at hn
  omega

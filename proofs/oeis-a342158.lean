import OMAStatements.S_oeis_a342158
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.Cofinite

namespace A342158

open OMA.S_oeis_a342158

open Filter

theorem prefix_large (q r d s B : ℕ) (hq : 0 < q) (hq' : q < 10) (hr : r < 10)
    (hd : 0 < d) (hs : s < d) :
    ∃ x > B, Prefix q r x ∧ x % d = s := by
  let e := B + 2 * d + 1
  have hp : B + 2 * d < 10 ^ e := by
    have h : e < 10 ^ e := Nat.lt_pow_self (by decide)
    have he : B + 2 * d < e := by dsimp [e]; omega
    exact he.trans h
  let base := (10 * q + r) * 10 ^ e
  let m := s + d - base % d
  have hm : m < 10 ^ e := by
    dsimp [m]
    omega
  have hb : 10 ^ e ≤ base := by
    exact Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨base + m, by omega, ⟨hq, hq', hr, e, m, hm, rfl⟩, ?_⟩
  have he : base + m = (base / d + 1) * d + s := by
    have hmod := Nat.mod_add_div base d
    have hsmall := Nat.mod_lt base hd
    change base + (s + d - base % d) = _
    rw [Nat.mul_comm (base / d + 1) d, Nat.mul_add, Nat.mul_one]
    omega
  rw [he, Nat.mul_comm (base / d + 1) d, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

theorem prefix_ten_admissible (previous x : ℕ) (hx : Prefix 1 0 x) :
    Admissible previous x :=
  Or.inr ⟨1, 0, hx, Nat.mod_one _⟩

/-- This part of the greedy rule applies whenever the preceding term
has two or more digits, so it leaves no pending first-digit requirement. -/
def GreedyAfterMulti (a : ℕ → ℕ) : Prop :=
  ∀ n x, 10 ≤ a n → (∀ i ≤ n, a i ≠ x) → Admissible (a n) x → a (n + 1) ≤ x

private theorem forces_value {a : ℕ → ℕ} (ha : Function.Injective a)
    (hg : GreedyAfterMulti a) (x : ℕ)
    (h : ∀ N, ∃ n ≥ N, 10 ≤ a n ∧ Admissible (a n) x) : ∃ n, a n = x := by
  by_contra! hx
  obtain ⟨N, hN⟩ := (eventually_atTop.1 (ha.nat_tendsto_atTop.eventually_ge_atTop (x + 1)))
  obtain ⟨n, hn, hmulti, hadm⟩ := h N
  have hle := hg n x hmulti (fun i _ => hx i) hadm
  have hgt := hN (n + 1) (by omega)
  omega

theorem range_contains_allowed {a : ℕ → ℕ} (ha : Function.Injective a)
    (hfirst : a 0 = 1) (hg : GreedyAfterMulti a) :
    ∀ x, Allowed x → ∃ n, a n = x := by
  have hten : ∀ x, Prefix 1 0 x → ∃ n, a n = x := by
    intro x hx
    apply forces_value ha hg x
    intro N
    obtain ⟨M, hM⟩ := eventually_atTop.1 (ha.nat_tendsto_atTop.eventually_ge_atTop 10)
    refine ⟨max N M, le_max_left _ _, hM _ (le_max_right _ _), ?_⟩
    exact prefix_ten_admissible _ _ hx
  have hremainder (d r N : ℕ) (hd : 0 < d) (hr : r < d) :
      ∃ n ≥ N, 10 ≤ a n ∧ a n % d = r := by
    let B := max 9 ((Finset.range N).sup a)
    obtain ⟨x, hx, hp, hmod⟩ := prefix_large 1 0 d r B (by decide) (by decide) (by decide) hd hr
    obtain ⟨n, hn⟩ := hten x hp
    refine ⟨n, ?_, ?_, hn ▸ hmod⟩
    · by_contra! hlt
      have hle : a n ≤ (Finset.range N).sup a := Finset.le_sup (Finset.mem_range.mpr hlt)
      rw [hn] at hle
      exact (not_lt_of_ge (hle.trans (le_max_right _ _))) hx
    · rw [hn]
      exact Nat.succ_le_of_lt ((le_max_left 9 _).trans_lt hx)
  intro x hx
  rcases hx with ⟨hx0, hx10⟩ | ⟨d, r, hp, hr⟩
  · by_cases hx1 : x = 1
    · exact ⟨0, hfirst.trans hx1.symm⟩
    · apply forces_value ha hg x
      intro N
      obtain ⟨n, hn, hm, hmod⟩ := hremainder x 1 N hx0 (by omega)
      exact ⟨n, hn, hm, Or.inl ⟨hx0, hx10, by omega⟩⟩
  · apply forces_value ha hg x
    intro N
    obtain ⟨n, hn, hm, hmod⟩ := hremainder d r N hp.1 hr
    exact ⟨n, hn, hm, Or.inr ⟨d, r, hp, hmod⟩⟩

end A342158

namespace A342158

open OMA.S_oeis_a342158

theorem prefix_ge_ten {q r x : ℕ} (h : Prefix q r x) : 10 ≤ x := by
  obtain ⟨hq, _, _, e, m, _, rfl⟩ := h
  have hp := Nat.pow_pos (a := 10) (by decide : 0 < 10) (n := e)
  exact (show 10 ≤ 10 * q + r by omega).trans
    ((Nat.le_mul_of_pos_right _ hp).trans (Nat.le_add_right _ _))

theorem prefix_leading {q r x : ℕ} (h : Prefix q r x) : Leading q x := by
  obtain ⟨hq, hq', hr, e, m, hm, rfl⟩ := h
  refine ⟨hq, hq', e + 1, ?_, ?_⟩
  · rw [pow_succ, Nat.mul_comm (10 ^ e) 10, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (show q * 10 ≤ 10 * q + r by omega)).trans
      (Nat.le_add_right _ _)
  · rw [pow_succ, Nat.mul_comm (10 ^ e) 10, ← Nat.mul_assoc]
    have hle := Nat.mul_le_mul_right (10 ^ e) (show 10 * q + r + 1 ≤ (q + 1) * 10 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hle
    exact (Nat.add_lt_add_left hm _).trans_le hle

private structure State where
  current : ℕ
  seen : Finset ℕ
  pending : Option (Fin 9)

private def Legal (s : State) (x : ℕ) : Prop :=
  x ∉ s.seen ∧ Admissible s.current x ∧
    ∀ d, s.pending = some d → Leading (d.val + 1) x

private theorem legal_exists (s : State) : ∃ x, Legal s x := by
  let q := (s.pending.getD 0).val + 1
  have hq : 0 < q := by dsimp [q]; omega
  have hq' : q < 10 := by
    dsimp [q]
    exact Nat.succ_lt_succ (s.pending.getD 0).isLt
  obtain ⟨x, hx, hp, _⟩ := prefix_large q (s.current % q) 1 0 (s.seen.sup id)
    hq hq' ((Nat.mod_lt _ hq).trans hq') (by decide) (by decide)
  refine ⟨x, ?_, Or.inr ⟨q, _, hp, rfl⟩, ?_⟩
  · intro hm
    exact (not_lt_of_ge (Finset.le_sup (f := id) hm)) hx
  · intro d hd
    have he : q = d.val + 1 := by simp [q, hd]
    simpa only [he] using prefix_leading hp

private noncomputable def chooseNext (s : State) : ℕ := by
  classical
  exact Nat.find (legal_exists s)

private theorem chooseNext_legal (s : State) : Legal s (chooseNext s) := by
  classical
  exact Nat.find_spec (legal_exists s)

private theorem chooseNext_min (s : State) (x : ℕ) (hx : Legal s x) : chooseNext s ≤ x := by
  classical
  exact Nat.find_min' (legal_exists s) hx

private def nextPending (previous x : ℕ) : Option (Fin 9) :=
  if h : x < 10 ∧ 0 < previous % x ∧ previous % x < 10 then
    some ⟨previous % x - 1, by omega⟩
  else none

private noncomputable def advance (s : State) : State :=
  let x := chooseNext s
  ⟨x, insert x s.seen, nextPending s.current x⟩

private noncomputable def run : ℕ → State
  | 0 => ⟨1, {1}, none⟩
  | n + 1 => advance (run n)

noncomputable def sequence (n : ℕ) : ℕ := (run n).current

private theorem seen_iff (n x : ℕ) : x ∈ (run n).seen ↔ ∃ i ≤ n, sequence i = x := by
  induction n with
  | zero => simp [run, sequence, eq_comm]
  | succ n ih =>
    change x ∈ insert (sequence (n + 1)) (run n).seen ↔ _
    rw [Finset.mem_insert, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n + 1, by omega, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases he : i = n + 1
      · subst i
        exact Or.inl h.symm
      · exact Or.inr ⟨i, by omega, h⟩

private theorem sequence_legal (n : ℕ) : Legal (run n) (sequence (n + 1)) :=
  chooseNext_legal (run n)

private theorem sequence_injective : Function.Injective sequence := by
  intro i j h
  by_contra hn
  wlog hlt : i < j generalizing i j
  · exact this h.symm (Ne.symm hn) (by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  exact (sequence_legal j).1 ((seen_iff _ _).2 ⟨i, by omega, h⟩)

private theorem sequence_pos (n : ℕ) : 0 < sequence n := by
  cases n with
  | zero => decide
  | succ n =>
    rcases (sequence_legal n).2.1 with ⟨h, _⟩ | ⟨_, _, h, _⟩
    · exact h
    · exact (by omega : 0 < 10).trans_le (prefix_ge_ten h)

private theorem pending_single (n : ℕ) (hs : sequence (n + 1) < 10) :
    ∃ d : Fin 9, (run (n + 1)).pending = some d ∧
      d.val + 1 = sequence n % sequence (n + 1) := by
  have hpos : 0 < sequence n % sequence (n + 1) := by
    rcases (sequence_legal n).2.1 with ⟨_, _, h⟩ | ⟨_, _, hp, _⟩
    · exact h
    · exact False.elim ((not_lt_of_ge (prefix_ge_ten hp)) hs)
  have hlt := (Nat.mod_lt (sequence n) (sequence_pos (n + 1))).trans hs
  let d : Fin 9 := ⟨sequence n % sequence (n + 1) - 1, by omega⟩
  refine ⟨d, ?_, by dsimp [d]; omega⟩
  change nextPending (sequence n) (sequence (n + 1)) = some d
  simp [nextPending, hs, hpos, hlt, d]

private theorem pending_multi (n : ℕ) (hm : 10 ≤ sequence n) : (run n).pending = none := by
  cases n with
  | zero => rfl
  | succ n =>
    change nextPending (sequence n) (sequence (n + 1)) = none
    simp [nextPending, show ¬sequence (n + 1) < 10 by omega]

theorem sequence_valid : Valid sequence := by
  refine ⟨sequence_injective, sequence_pos, ?_⟩
  intro n
  rcases (sequence_legal n).2.1 with ⟨_, hs, _⟩ | h
  · obtain ⟨d, hd, he⟩ := pending_single n hs
    exact Or.inl ⟨hs, he ▸ (sequence_legal (n + 1)).2.2 d hd⟩
  · exact Or.inr h

private theorem pending_some (n : ℕ) (d : Fin 9)
    (hd : (run (n + 1)).pending = some d) :
    sequence (n + 1) < 10 ∧ d.val + 1 = sequence n % sequence (n + 1) := by
  change nextPending (sequence n) (sequence (n + 1)) = some d at hd
  unfold nextPending at hd
  split at hd
  · rename_i h
    have he := congrArg Fin.val (Option.some.inj hd)
    dsimp at he
    exact ⟨h.1, by omega⟩
  · contradiction

theorem sequence_earliest : Earliest sequence := by
  refine ⟨sequence_valid, ?_⟩
  intro a ha n he
  cases n with
  | zero => exact ha.2.1 0
  | succ n =>
    apply chooseNext_min
    refine ⟨?_, ?_, ?_⟩
    · intro hm
      obtain ⟨i, hi, hv⟩ := (seen_iff _ _).mp hm
      exact (show i ≠ n + 1 by omega) (ha.1 ((he i (by omega)).symm.trans hv))
    · have hf := ha.2.2 n
      rw [← he n (by omega)] at hf
      rcases hf with ⟨hs, hlead⟩ | hm
      · exact Or.inl ⟨ha.2.1 _, hs, hlead.1⟩
      · exact Or.inr hm
    · intro d hd
      cases n with
      | zero => contradiction
      | succ n =>
        obtain ⟨hs, hr⟩ := pending_some n d hd
        rw [he (n+1) (by omega)] at hs
        rw [he n (by omega), he (n+1) (by omega)] at hr
        rcases ha.2.2 n with ⟨_, hf⟩ | ⟨q, r, hm, _⟩
        · exact hr ▸ hf
        · exact False.elim ((not_lt_of_ge (prefix_ge_ten hm)) hs)

theorem sequence_greedy_after_multi : GreedyAfterMulti sequence := by
  intro n x hmulti hf hx
  apply chooseNext_min
  refine ⟨?_, hx, ?_⟩
  · intro hm
    obtain ⟨i, hi, h⟩ := (seen_iff _ _).mp hm
    exact hf i hi h
  · intro d hd
    rw [pending_multi n hmulti] at hd
    contradiction

theorem range_eq_allowed (x : ℕ) : (∃ n, sequence n = x) ↔ Allowed x := by
  constructor
  · rintro ⟨n, rfl⟩
    cases n with
    | zero => exact Or.inl (by decide)
    | succ n =>
      rcases (sequence_legal n).2.1 with ⟨h0, h10, _⟩ | ⟨d, r, hp, hr⟩
      · exact Or.inl ⟨h0, h10⟩
      · exact Or.inr ⟨d, r, hp, hr ▸ Nat.mod_lt _ hp.1⟩
  · exact range_contains_allowed sequence_injective rfl sequence_greedy_after_multi x

end A342158

theorem OMA.solution : type_of% @OMA.S_oeis_a342158.main := by
  refine ⟨A342158.sequence, ⟨A342158.sequence_earliest, A342158.range_eq_allowed⟩, ?_⟩
  intro a ha
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    exact le_antisymm
      (ha.1.2 _ A342158.sequence_valid n ih)
      (A342158.sequence_earliest.2 _ ha.1.1 n (fun i hi => (ih i hi).symm))

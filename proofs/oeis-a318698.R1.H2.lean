import OMAReductions.R_oeis_a318698_R1
import Mathlib

namespace OMA.R_oeis_a318698_R1
open OMA.S_oeis_a318698

private lemma digit_exists (x : ℕ) : ∃ d, d ∈ digits x := by
  by_cases h : x = 0
  · subst x
    exact ⟨0, by simp [digits]⟩
  · exact List.exists_mem_of_ne_nil _ (by simpa [digits, h] using (Nat.digits_ne_nil_iff_ne_zero (b := 10)).2 h)

private lemma digit_bound {x d : ℕ} (h : d ∈ digits x) : d < 10 := by
  by_cases hx : x = 0
  · simp [digits, hx] at h
    omega
  · exact Nat.digits_lt_base (by decide) (by simpa [digits, hx] using h)

private lemma bridge (p d e B : ℕ) (hp : p < 2) (hd : d < 10) (he : e < 10) :
    ∃ y > B, y % 2 = p ∧ d ∈ digits y ∧ e ∈ digits y := by
  let z := e + 10 * (B+1)
  let w := d + 10 * z
  let y := p + 10 * w
  have hz : z ≠ 0 := by dsimp [z]; omega
  have hw : w ≠ 0 := by dsimp [w]; omega
  have hy : y ≠ 0 := by dsimp [y]; omega
  have h₁ : Nat.digits 10 y = p :: Nat.digits 10 w :=
    Nat.digits_add 10 (by decide) p w (by omega) (Or.inr hw)
  have h₂ : Nat.digits 10 w = d :: Nat.digits 10 z :=
    Nat.digits_add 10 (by decide) d z hd (Or.inr hz)
  have h₃ : Nat.digits 10 z = e :: Nat.digits 10 (B+1) :=
    Nat.digits_add 10 (by decide) e (B+1) he (Or.inr (by omega))
  refine ⟨y, ?_, ?_, ?_⟩
  · dsimp [y, w, z]; omega
  · dsimp [y]; omega
  · simp [digits, hy, h₁, h₂, h₃]

private lemma elig_exists (s : Finset ℕ) (v p : ℕ) : ∃ x, eligible s v p x := by
  obtain ⟨d, hd⟩ := digit_exists v
  obtain ⟨y, hy, hp, had, _⟩ := bridge (p%2) d 0 (s.sup id)
    (Nat.mod_lt _ (by decide)) (digit_bound hd) (by decide)
  refine ⟨y, ?_, hp, d, hd, had⟩
  intro h
  have hs : y ≤ s.sup id := Finset.le_sup (f := id) h
  omega

private lemma next_spec (s : Finset ℕ) (v p : ℕ) : eligible s v p (next s v p) := by
  classical
  simpa only [next, dif_pos (elig_exists s v p)] using Nat.find_spec (elig_exists s v p)

private lemma next_min {s : Finset ℕ} {v p x : ℕ} (h : eligible s v p x) : next s v p ≤ x := by
  classical
  simpa only [next, dif_pos (elig_exists s v p)] using Nat.find_min' (elig_exists s v p) h

private lemma step (n : ℕ) : a 1 (n+1) = next (state 1 n).2 (a 1 n) (n+1+1) := by
  simp [a, state]

private lemma seen_step (n : ℕ) : (state 1 (n+1)).2 = insert (a 1 (n+1)) (state 1 n).2 := by
  simp [a, state]

private lemma seen_iff (n x : ℕ) : x ∈ (state 1 n).2 ↔ ∃ j ≤ n, a 1 j = x := by
  induction n with
  | zero => simp [state, a, eq_comm]
  | succ n ih =>
    rw [seen_step, Finset.mem_insert, ih]
    constructor
    · rintro (h | ⟨j, hj, he⟩)
      · exact ⟨n+1, le_rfl, h.symm⟩
      · exact ⟨j, by omega, he⟩
    · rintro ⟨j, hj, he⟩
      by_cases h : j = n+1
      · exact Or.inl (by simpa [h] using he.symm)
      · exact Or.inr ⟨j, by omega, he⟩

private lemma a_inj : Function.Injective (a 1) := by
  have hlt : ∀ i j, i < j → a 1 i ≠ a 1 j := by
    intro i j hij h
    cases j with
    | zero => omega
    | succ n =>
      have hh := (next_spec (state 1 n).2 (a 1 n) (n+1+1)).1
      rw [← step n] at hh
      exact hh ((seen_iff n _).2 ⟨i, by omega, h⟩)
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (hlt i j hij h).elim
  · exact hij
  · exact (hlt j i hij h.symm).elim

private lemma a_par (n : ℕ) : a 1 n % 2 = (n+1)%2 := by
  cases n with
  | zero => simp [a, state]
  | succ n => rw [step]; exact (next_spec _ _ _).2.1

private lemma force (x : ℕ)
    (h : ∀ N : ℕ, ∃ n > N, a 1 n % 2 ≠ x % 2 ∧ shares (a 1 n) x) : ∃ n, a 1 n = x := by
  classical
  by_contra hm
  let f : ℕ → ℕ := fun n => a 1 (n+1)
  have hf : Function.Injective f := by
    intro i j hij
    have hij' : i+1 = j+1 := a_inj hij
    omega
  have fin : (f ⁻¹' Set.Iic x).Finite := (Set.finite_Iic x).preimage hf.injOn
  obtain ⟨N, hN⟩ := fin.bddAbove
  obtain ⟨n, hn, hp, hsh⟩ := h N
  have hnmem : n ∈ f ⁻¹' Set.Iic x := by
    change a 1 (n+1) ≤ x
    rw [step]
    apply next_min
    refine ⟨fun hh => hm (by obtain ⟨j, _, hj⟩ := (seen_iff n x).1 hh; exact ⟨j, hj⟩), ?_, hsh⟩
    have hpar := a_par n
    omega
  exact (not_lt_of_ge (hN hnmem)) hn

private lemma lift_bridge (p d e N : ℕ) (hp : p < 2) (hd : d < 10) (he : e < 10)
    (h : ∀ y, y % 2 = p → d ∈ digits y → ∃ n, a 1 n = y) :
    ∃ n > N, a 1 n % 2 = p ∧ e ∈ digits (a 1 n) := by
  let s := Finset.range (N+1)
  obtain ⟨y, hy, hyp, hyd, hye⟩ := bridge p d e (s.sup (a 1)) hp hd he
  obtain ⟨n, rfl⟩ := h y hyp hyd
  refine ⟨n, ?_, hyp, hye⟩
  by_contra hn
  have hns : n ∈ s := Finset.mem_range.2 (by omega)
  exact (not_lt_of_ge (Finset.le_sup (f := a 1) hns)) hy

private lemma initial : ∃ d < 10, ∀ x, x % 2 = 0 → d ∈ digits x → ∃ n, a 1 n = x := by
  classical
  let f : ℕ → Fin 10 := fun k => ⟨Classical.choose (digit_exists (a 1 (2*k))),
    digit_bound (Classical.choose_spec (digit_exists (a 1 (2*k))))⟩
  obtain ⟨d, hd⟩ := Finite.exists_infinite_fiber f
  refine ⟨d.val, d.isLt, ?_⟩
  intro x hx hdx
  apply force
  intro N
  obtain ⟨k, hk, hNk⟩ := (Set.infinite_coe_iff.mp hd).exists_gt N
  have hfk : f k = d := hk
  have hkd : (f k).val ∈ digits (a 1 (2*k)) := Classical.choose_spec (digit_exists (a 1 (2*k)))
  rw [hfk] at hkd
  refine ⟨2*k, by omega, ?_, d.val, hkd, hdx⟩
  have hpar := a_par (2*k)
  omega

end OMA.R_oeis_a318698_R1

open OMA.S_oeis_a318698 in
open OMA.R_oeis_a318698_R1 in
theorem OMA.solution : OMA.R_oeis_a318698_R1.H2 := by
  refine ⟨a_inj, ?_⟩
  obtain ⟨d, hd, hEvenD⟩ := initial
  have hOdd : ∀ x, x % 2 = 1 → ∃ n, a 1 n = x := by
    intro x hx
    obtain ⟨e, he⟩ := digit_exists x
    apply force
    intro N
    obtain ⟨n, hn, hp, hne⟩ := lift_bridge 0 d e N (by decide) hd (digit_bound he) hEvenD
    exact ⟨n, hn, by omega, e, hne, he⟩
  intro x
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · obtain ⟨e, he⟩ := digit_exists x
    apply force
    intro N
    obtain ⟨n, hn, hp, hne⟩ := lift_bridge 1 e e N (by decide) (digit_bound he) (digit_bound he)
      (fun y hy _ => hOdd y hy)
    exact ⟨n, hn, by omega, e, hne, he⟩
  · exact hOdd x hx

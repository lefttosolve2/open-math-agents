import OMAStatements.S_mo_117877
import Mathlib

/-!
# MathOverflow 117877: `e₃(ℤ_n) ≤ e₃({1,…,n}) ≤ e₃(ℤ_{2n})`

AI-assisted proof (Claude). Credit: @timlantin.
Source: https://mathoverflow.net/questions/117877

Both inequalities are by injective transfer of 3-AP-free sets:
* `S ⊆ ZMod n` goes to `{x.val + 1 : x ∈ S} ⊆ {1,…,n}`; an integer relation `a + b = 2c`
  reduces mod `n` to a relation in `ZMod n`.
* `S ⊆ {1,…,n}` goes to its image in `ZMod (2n)`; the cast is injective on `{1,…,n}` and a
  congruence `a + b ≡ 2c (mod 2n)` with `a, b, c ∈ [1,n]` forces `a + b = 2c`.
-/

namespace OMA.P117877

open OMA.S_mo_117877

theorem bddNat (n : ℕ) :
    BddAbove {k : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ APFreeNat S ∧ S.card = k} := by
  refine ⟨n, ?_⟩
  rintro k ⟨S, hS, -, rfl⟩
  have := Finset.card_le_card hS
  simpa using this

theorem bddMod (n : ℕ) [NeZero n] :
    BddAbove {k : ℕ | ∃ S : Finset (ZMod n), APFreeMod n S ∧ S.card = k} := by
  refine ⟨Fintype.card (ZMod n), ?_⟩
  rintro k ⟨S, -, rfl⟩
  exact Finset.card_le_univ S

theorem first (n : ℕ) (hn : 1 ≤ n) : e3Mod n ≤ e3Nat n := by
  haveI : NeZero n := ⟨by omega⟩
  unfold e3Mod
  apply csSup_le
  · exact ⟨0, ∅, by intro a ha; simp at ha, rfl⟩
  rintro k ⟨S, hS, rfl⟩
  have hinj : Function.Injective (fun x : ZMod n => x.val + 1) := by
    intro x y hxy
    apply ZMod.val_injective n
    simpa using hxy
  apply le_csSup (bddNat n)
  refine ⟨S.image (fun x : ZMod n => x.val + 1), ?_, ?_, Finset.card_image_of_injective _ hinj⟩
  · intro t ht
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ht
    have := ZMod.val_lt x
    simp only [Finset.mem_Icc]
    omega
  · intro a ha b hb c hc hab hac hbc h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
    refine hS x hx y hy z hz (fun e => hab (by rw [e])) (fun e => hac (by rw [e]))
      (fun e => hbc (by rw [e])) ?_
    have h' : x.val + y.val = 2 * z.val := by omega
    have h2 := congrArg (Nat.cast : ℕ → ZMod n) h'
    simpa using h2

theorem second (n : ℕ) (hn : 1 ≤ n) : e3Nat n ≤ e3Mod (2 * n) := by
  haveI : NeZero (2 * n) := ⟨by omega⟩
  unfold e3Nat
  apply csSup_le
  · exact ⟨0, ∅, by simp, by intro a ha; simp at ha, rfl⟩
  rintro k ⟨S, hSub, hS, rfl⟩
  have hb : ∀ a ∈ S, 1 ≤ a ∧ a ≤ n := fun a ha => Finset.mem_Icc.mp (hSub ha)
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod (2 * n)) (S : Set ℕ) := by
    intro a ha b hb' hab
    have h1 := hb a ha
    have h2 := hb b hb'
    have h3 := (ZMod.natCast_eq_natCast_iff' a b (2 * n)).mp hab
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
    exact h3
  apply le_csSup (bddMod (2 * n))
  refine ⟨S.image (Nat.cast : ℕ → ZMod (2 * n)), ?_, Finset.card_image_of_injOn hinj⟩
  intro a ha b hb' c hc hab hac hbc h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb'
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
  refine hS x hx y hy z hz (fun e => hab (by rw [e])) (fun e => hac (by rw [e]))
    (fun e => hbc (by rw [e])) ?_
  have h1 := hb x hx
  have h2 := hb y hy
  have h3 := hb z hz
  have h4 : ((x + y : ℕ) : ZMod (2 * n)) = ((2 * z : ℕ) : ZMod (2 * n)) := by
    push_cast
    exact h
  have h5 := (ZMod.natCast_eq_natCast_iff _ _ _).mp h4
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd.mp h5)
  push_cast at hk
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hx1 : (1 : ℤ) ≤ x := by exact_mod_cast h1.1
  have hx2 : (x : ℤ) ≤ n := by exact_mod_cast h1.2
  have hy1 : (1 : ℤ) ≤ y := by exact_mod_cast h2.1
  have hy2 : (y : ℤ) ≤ n := by exact_mod_cast h2.2
  have hz1 : (1 : ℤ) ≤ z := by exact_mod_cast h3.1
  have hz2 : (z : ℤ) ≤ n := by exact_mod_cast h3.2
  have hk1 : k < 1 := by
    by_contra hc'
    have : (1 : ℤ) ≤ k := by omega
    nlinarith
  have hk2 : -1 < k := by
    by_contra hc'
    have : k ≤ -1 := by omega
    nlinarith
  have hk0 : k = 0 := by omega
  subst hk0
  have : (x : ℤ) + y = 2 * z := by linarith
  exact_mod_cast this

end OMA.P117877

theorem OMA.solution : type_of% @OMA.S_mo_117877.main := by
  intro n hn
  exact ⟨OMA.P117877.first n hn, OMA.P117877.second n hn⟩

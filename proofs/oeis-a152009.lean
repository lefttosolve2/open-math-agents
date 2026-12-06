import OMAStatements.S_oeis_a152009
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.Ring

namespace OMA.P_oeis_a152009
open OMA.S_oeis_a152009

private lemma ss (f : ℕ → ℕ) (hi : (Set.range f)ᶜ.Infinite) : StrictMono (sieve f) :=
  strictMono_nat_of_lt_succ fun n =>
    Nat.lt_succ_of_le (Nat.nth_strictMono hi).le_apply

private lemma sc (f : ℕ → ℕ) (hi : (Set.range f)ᶜ.Infinite) : (Set.range (sieve f))ᶜ.Infinite := by
  let e := Nat.nth (· ∉ Set.range f)
  have he := Nat.nth_strictMono hi
  have hskip : f 0 < e (f 0) := lt_of_le_of_ne he.le_apply fun hx => Nat.nth_mem_of_infinite hi (f 0) ⟨0, hx⟩
  have hgap (j : ℕ) (hj : f 0 ≤ j) : j < e j := by
    have h := he.add_le_nat (j - f 0) (f 0); rw [Nat.sub_add_cancel hj] at h
    calc j = f 0 + (j - f 0) := by omega
      _ < e (f 0) + (j - f 0) := Nat.add_lt_add_right hskip _
      _ ≤ e j := by rw [Nat.add_comm]; exact h
  have hs := ss f hi
  apply Set.infinite_of_forall_exists_gt; intro a
  let k := max a (f 0)
  have hk : k ≤ sieve f k := hs.le_apply
  refine ⟨sieve f k + 1, ?_, by have := le_max_left a (f 0); omega⟩
  rintro ⟨m, hm⟩
  by_cases hm' : m ≤ k
  · have := hs.monotone hm'; omega
  · have := hs.monotone (by omega : k + 1 ≤ m); change e (sieve f k) + 1 ≤ sieve f m at this
    have := hgap (sieve f k) (le_trans (le_max_right a (f 0)) hk); omega

private lemma rp (f : ℕ → ℕ) (x : ℕ) :
    ∀ [DecidablePred (· ∈ Set.range f)] [DecidablePred (· ∉ Set.range f)],
      ((Finset.range x).filter (· ∈ Set.range f)).card + Nat.count (· ∉ Set.range f) x = x := by
  intro _ _; rw [Nat.count_eq_card_filter_range]
  simpa using Finset.card_filter_add_card_filter_not (s := Finset.range x) (· ∈ Set.range f)

private lemma rl (f : ℕ → ℕ) (hf : StrictMono f) (hi : (Set.range f)ᶜ.Infinite)
    (k : ℕ) (hp : ∀ i ≤ k, f i = tri i) :
    tri (k + 1) ≤ Nat.nth (· ∉ Set.range f) (tri k) + 1 := by
  classical
  let x := tri k + k + 1
  have hsub : (Finset.range (k + 1)).image f ⊆ (Finset.range x).filter (· ∈ Set.range f) := by
    intro z hz; obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hz
    have hle : f i ≤ tri k := (hf.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hi'))).trans_eq (hp k le_rfl)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [x]; omega), ⟨i, rfl⟩⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf.injective, Finset.card_range] at hcard
  have hsplit := rp f x
  have hcount : Nat.count (· ∉ Set.range f) x ≤ tri k := by dsimp [x] at *; omega
  have hlow := (Nat.count_le_iff_le_nth (p := (· ∉ Set.range f)) hi).mp hcount
  change tri k + k + 2 ≤ _; dsimp [x] at hlow; omega

private lemma re (f : ℕ → ℕ) (hf : StrictMono f) (hi : (Set.range f)ᶜ.Infinite)
    (k : ℕ) (hp : ∀ i ≤ k, f i = tri i) (hn : tri (k + 1) ≤ f (k + 1)) :
    Nat.nth (· ∉ Set.range f) (tri k) + 1 = tri (k + 1) := by
  classical
  have hsub : (Finset.range (tri (k + 1))).filter (· ∈ Set.range f) ⊆ (Finset.range (k + 1)).image f := by
    intro z hz; obtain ⟨hlt, i, rfl⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (hf.lt_iff_lt.mp ((Finset.mem_range.mp hlt).trans_le hn)), rfl⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf.injective, Finset.card_range] at hcard
  have hsplit := rp f (tri (k + 1))
  have htri : tri (k + 1) = tri k + k + 2 := rfl
  exact Nat.le_antisymm (Nat.nth_lt_of_lt_count (by omega)) (rl f hf hi k hp)

private lemma pp {f : ℕ → ℕ} (hf : StrictMono f) (hc : (Set.range f)ᶜ.Infinite)
    {k : ℕ} (h : ∀ i ≤ k, f i = tri i) : ∀ i ≤ k, sieve f i = tri i := fun i hi => by
  induction i with
  | zero => rfl
  | succ i ih =>
    change step f (sieve f i) = tri (i + 1); rw [ih (by omega)]
    exact re f hf hc i (fun j hj => h j (by omega)) (h (i + 1) hi).symm.le

private lemma ep {f : ℕ → ℕ} (hf : StrictMono f) (hc : (Set.range f)ᶜ.Infinite)
    {k : ℕ} (h : ∀ i ≤ k, f i = tri i) : ∀ i ≤ k + 1, sieve (sieve f) i = tri i := by
  have f1 := pp hf hc h; have hs := ss f hc; have hi := sc f hc; have f2 := pp hs hi f1
  have nxt : tri (k + 1) ≤ sieve f (k + 1) := by change tri (k + 1) ≤ step f (sieve f k); rw [f1 k (by omega)]; exact rl f hf hc k h
  intro i hle; rcases Nat.lt_or_eq_of_le hle with hlt | rfl
  · exact f2 i (by omega)
  · change step (sieve f) (sieve (sieve f) k) = tri (k + 1); rw [f2 k (by omega)]; exact re _ hs hi k f1 nxt

private lemma vi (f : ℕ → ℕ) (hc : (Set.range f)ᶜ.Infinite) (m : ℕ) (hm : 0 < m) :
    StrictMono (sieve^[m] f) ∧ (Set.range (sieve^[m] f))ᶜ.Infinite := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have prev : (Set.range (sieve^[m] f))ᶜ.Infinite := match m with | 0 => hc | _ + 1 => (ih (by omega)).2
    exact ⟨ss _ prev, sc _ prev⟩

private lemma sp (f : ℕ → ℕ) (hc : (Set.range f)ᶜ.Infinite) (k m : ℕ) (hm : 2 * k + 1 ≤ m) :
    ∀ i ≤ k, (sieve^[m] f) i = tri i := by
  induction k generalizing m with
  | zero =>
    obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    rw [Function.iterate_succ_apply']; intro i hi
    obtain rfl : i = 0 := by omega
    rfl
  | succ k ih =>
    obtain ⟨q, rfl⟩ : ∃ q, m = q + 2 := ⟨m - 2, by omega⟩
    obtain ⟨hs, hi⟩ := vi f hc q (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ep hs hi (ih q (by omega))

private lemma tf (k : ℕ) : tri k + 1 = (k + 1) * (k + 2) / 2 := by
  have dbl : ∀ i, (tri i + 1) * 2 = (i + 1) * (i + 2) := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [show (tri (i + 1) + 1) * 2 = (tri i + 1) * 2 + 2 * (i + 2) by rw [tri]; omega, ih]; ring
  rw [← dbl k]; omega

end OMA.P_oeis_a152009

theorem OMA.solution : type_of% @OMA.S_oeis_a152009.main := fun f hc k =>
  open OMA.P_oeis_a152009 in ⟨2 * k + 1, fun _ hm => by rw [sp f hc k _ hm k (by omega)]; exact tf k⟩

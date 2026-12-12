import OMAReductions.R_oeis_a322051_R1

/-!
# A322051, step R1.H1: consecutive dyadic rows agree, from static self-similarity

Reduction oeis-a322051.R1.H1.R2 of step oeis-a322051.R1.H1
Credit: @lucianotolomei

`row n j` is the number of cells born at time `2^n + j`, divided by 8, in the
knight-move Ulam-Warburton automaton. The step asks that rows `n` and `n+1` agree
for `j < L(n)`. This reduction removes the dynamics: it only assumes facts about
the two configurations `gen (2^n)` and `gen (2^(n+1))`.

* `H1`: at every dyadic time `2^n`, the cells born are exactly the eight "tips"
  `2^n • k`, where `k` is a knight move.
* `H2`: for `n ≥ 2`, `gen (2^(n+1))` around the tip `2^(n+1) • k` coincides with
  `gen (2^n)` around `2^n • k`, inside the octagon `|x|,|y| ≤ 2m`, `|x ± y| ≤ 3m`
  with `m = (2^n+2)/3`.
* `H3`: the single exceptional entry `row 3 3 = row 4 3`. Here `L(3) = 4` is one more
  than the generic bound.

Checked by computer: `H1` for n ≤ 9 and `H2` for 2 ≤ n ≤ 8 (C simulation of the
automaton, plus `#eval` of these exact Lean statements for n ≤ 5 and n ≤ 4). Both are
conjectural beyond that. `H3` is a finite computation; both sides equal 30.

The basic lemmas `mem_nbrs`, `mem_gen_succ` and `gen_mono` follow those in the reduction
oeis-a322051.R1.H1.R1 by rantech-za (open pull request 194167).

Proof idea:
* Unique parent: the ON neighbour of a newborn cell was itself born one step
  earlier. So after time `s = 2^n` every newborn descends by knight moves from a
  tip, and a cell born at `s + j` lies in the octagon of radius `j` around a tip
  (`confine`).
* Octagons of radii `a`, `b` around distinct tips are disjoint when `3(a+b) < 2s`
  (`sep`). So until time `s + L(n)` every cell away from the tips keeps its status
  from time `s` (`stay`).
* By induction on `j` (`Mthm`), the configurations around corresponding tips at
  times `s + j` and `2s + j` agree on the octagon of radius `j`. The births then
  split over the eight tips (`decomp`), and the counts agree (`compare`).
-/

namespace OMA.R_oeis_a322051_R1_H1_R2

open OMA.S_oeis_a322051

/-- At every dyadic time the newborn cells are exactly the eight tips `2^n • k`. -/
def H1 : Prop := ∀ n : ℕ, gen (2^n) \ gen (2^n - 1) = knight.image (fun k => (((2^n:ℕ):ℤ) • (k)))

/-- Local self-similarity near the tips of the configurations at consecutive dyadic times. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ k ∈ knight, ∀ v : ℤ × ℤ, (-2*(((2^n + 2) / 3:ℕ):ℤ) ≤ (v).1 ∧ (v).1 ≤ 2*(((2^n + 2) / 3:ℕ):ℤ) ∧ -2*(((2^n + 2) / 3:ℕ):ℤ) ≤ (v).2 ∧ (v).2 ≤ 2*(((2^n + 2) / 3:ℕ):ℤ) ∧ (v).1 + (v).2 ≤ 3*(((2^n + 2) / 3:ℕ):ℤ) ∧ (v).1 - (v).2 ≤ 3*(((2^n + 2) / 3:ℕ):ℤ) ∧ -(v).1 + (v).2 ≤ 3*(((2^n + 2) / 3:ℕ):ℤ) ∧ -(v).1 - (v).2 ≤ 3*(((2^n + 2) / 3:ℕ):ℤ)) →
  ((((2^n:ℕ):ℤ) • (k)) + v ∈ gen (2^n) ↔ (((2^(n+1):ℕ):ℤ) • (k)) + v ∈ gen (2^(n+1)))

/-- The exceptional entry of the prefix (row 3 has agreement length 4). -/
def H3 : Prop := row 3 3 = row 4 3


lemma mem_nbrs (a c : ℤ × ℤ) : c ∈ nbrs a ↔ c - a ∈ knight := by
  simp only [nbrs, Finset.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩; simpa using hd
  · intro h; exact ⟨c - a, h, by abel⟩

lemma knight_neg (d : ℤ × ℤ) : -d ∈ knight ↔ d ∈ knight := by
  obtain ⟨a, b⟩ := d
  simp only [knight, Finset.mem_insert, Finset.mem_singleton, Prod.neg_mk, Prod.mk.injEq]
  omega

lemma nbrs_symm (a c : ℤ × ℤ) : c ∈ nbrs a ↔ a ∈ nbrs c := by
  rw [mem_nbrs, mem_nbrs, ← knight_neg, neg_sub]

lemma mem_gen_succ (m : ℕ) (c : ℤ × ℤ) : c ∈ gen (m+1) ↔ c ∈ gen m ∨
    ((∃ a ∈ gen m, c ∈ nbrs a) ∧ c ∉ gen m ∧ ((nbrs c).filter (fun d => d ∈ gen m)).card = 1) := by
  simp [gen]

lemma gen_mono_succ (m : ℕ) : gen m ⊆ gen (m+1) := by
  intro c hc; rw [mem_gen_succ]; exact Or.inl hc

lemma gen_mono {m k : ℕ} (h : m ≤ k) : gen m ⊆ gen k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (gen_mono_succ k)

/-- A cell born at `t+1` has exactly one ON neighbour at time `t`. -/
lemma one_nbr {t : ℕ} {c : ℤ × ℤ} (h : c ∈ gen (t+1)) (h' : c ∉ gen t) :
    ((nbrs c).filter (fun d => d ∈ gen t)).card = 1 := by
  rw [mem_gen_succ] at h
  rcases h with h | h
  · exact absurd h h'
  · exact h.2.2

/-- Unique parent: the ON neighbour of a cell born at `t+2` was itself born at `t+1`. -/
lemma parent_new {t : ℕ} {c p : ℤ × ℤ} (h : c ∈ gen (t+2)) (h' : c ∉ gen (t+1))
    (hp : p ∈ nbrs c) (hpg : p ∈ gen (t+1)) : p ∉ gen t := by
  intro hpt
  have h1 := one_nbr h h'
  have hsub : (nbrs c).filter (fun d => d ∈ gen t) ⊆ (nbrs c).filter (fun d => d ∈ gen (t+1)) :=
    by intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, gen_mono_succ t hx.2⟩
  have hne : ((nbrs c).filter (fun d => d ∈ gen t)).Nonempty := ⟨p, by simp [hp, hpt]⟩
  have hc1 : ((nbrs c).filter (fun d => d ∈ gen t)).card = 1 := by
    have := Finset.card_le_card hsub
    have := hne.card_pos
    omega
  have hct : c ∉ gen t := fun hc => h' (gen_mono_succ t hc)
  apply h'
  rw [mem_gen_succ]
  exact Or.inr ⟨⟨p, hpt, (nbrs_symm p c).2 hp⟩, hct, hc1⟩


lemma oct_step {r : ℕ} {v d : ℤ × ℤ} (hv : (-2*((r:ℕ):ℤ) ≤ (v).1 ∧ (v).1 ≤ 2*((r:ℕ):ℤ) ∧ -2*((r:ℕ):ℤ) ≤ (v).2 ∧ (v).2 ≤ 2*((r:ℕ):ℤ) ∧ (v).1 + (v).2 ≤ 3*((r:ℕ):ℤ) ∧ (v).1 - (v).2 ≤ 3*((r:ℕ):ℤ) ∧ -(v).1 + (v).2 ≤ 3*((r:ℕ):ℤ) ∧ -(v).1 - (v).2 ≤ 3*((r:ℕ):ℤ))) (hd : d ∈ knight) : (-2*((r+1:ℕ):ℤ) ≤ (v + d).1 ∧ (v + d).1 ≤ 2*((r+1:ℕ):ℤ) ∧ -2*((r+1:ℕ):ℤ) ≤ (v + d).2 ∧ (v + d).2 ≤ 2*((r+1:ℕ):ℤ) ∧ (v + d).1 + (v + d).2 ≤ 3*((r+1:ℕ):ℤ) ∧ (v + d).1 - (v + d).2 ≤ 3*((r+1:ℕ):ℤ) ∧ -(v + d).1 + (v + d).2 ≤ 3*((r+1:ℕ):ℤ) ∧ -(v + d).1 - (v + d).2 ≤ 3*((r+1:ℕ):ℤ)) := by
  obtain ⟨x, y⟩ := v
  simp only [knight, Finset.mem_insert, Finset.mem_singleton] at hd
  push_cast at hv ⊢
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Prod.mk_add_mk] at hv ⊢ <;> omega

lemma oct_mono {a b : ℕ} {v : ℤ × ℤ} (h : (-2*((a:ℕ):ℤ) ≤ (v).1 ∧ (v).1 ≤ 2*((a:ℕ):ℤ) ∧ -2*((a:ℕ):ℤ) ≤ (v).2 ∧ (v).2 ≤ 2*((a:ℕ):ℤ) ∧ (v).1 + (v).2 ≤ 3*((a:ℕ):ℤ) ∧ (v).1 - (v).2 ≤ 3*((a:ℕ):ℤ) ∧ -(v).1 + (v).2 ≤ 3*((a:ℕ):ℤ) ∧ -(v).1 - (v).2 ≤ 3*((a:ℕ):ℤ))) (hab : a ≤ b) : (-2*((b:ℕ):ℤ) ≤ (v).1 ∧ (v).1 ≤ 2*((b:ℕ):ℤ) ∧ -2*((b:ℕ):ℤ) ≤ (v).2 ∧ (v).2 ≤ 2*((b:ℕ):ℤ) ∧ (v).1 + (v).2 ≤ 3*((b:ℕ):ℤ) ∧ (v).1 - (v).2 ≤ 3*((b:ℕ):ℤ) ∧ -(v).1 + (v).2 ≤ 3*((b:ℕ):ℤ) ∧ -(v).1 - (v).2 ≤ 3*((b:ℕ):ℤ)) := by
  have : (a:ℤ) ≤ b := by exact_mod_cast hab
  omega

/-- Confinement: if the births at time `s = t0+1` are among the eight tips, then every
cell born at time `s + j` lies in the octagon of radius `j` around some tip. -/
theorem confine (t0 : ℕ) (hE : (∀ c, c ∈ gen (t0+1) → c ∉ gen t0 → ∃ k ∈ knight, c = (((t0+1:ℕ):ℤ) • (k)))) :
    ∀ j : ℕ, ∀ c, c ∈ gen (t0+1+j) → c ∉ gen (t0+j) →
      ∃ k ∈ knight, (-2*((j:ℕ):ℤ) ≤ (c - (((t0+1:ℕ):ℤ) • (k))).1 ∧ (c - (((t0+1:ℕ):ℤ) • (k))).1 ≤ 2*((j:ℕ):ℤ) ∧ -2*((j:ℕ):ℤ) ≤ (c - (((t0+1:ℕ):ℤ) • (k))).2 ∧ (c - (((t0+1:ℕ):ℤ) • (k))).2 ≤ 2*((j:ℕ):ℤ) ∧ (c - (((t0+1:ℕ):ℤ) • (k))).1 + (c - (((t0+1:ℕ):ℤ) • (k))).2 ≤ 3*((j:ℕ):ℤ) ∧ (c - (((t0+1:ℕ):ℤ) • (k))).1 - (c - (((t0+1:ℕ):ℤ) • (k))).2 ≤ 3*((j:ℕ):ℤ) ∧ -(c - (((t0+1:ℕ):ℤ) • (k))).1 + (c - (((t0+1:ℕ):ℤ) • (k))).2 ≤ 3*((j:ℕ):ℤ) ∧ -(c - (((t0+1:ℕ):ℤ) • (k))).1 - (c - (((t0+1:ℕ):ℤ) • (k))).2 ≤ 3*((j:ℕ):ℤ)) := by
  intro j
  induction j with
  | zero =>
    intro c h h'
    obtain ⟨k, hk, rfl⟩ := hE c h h'
    exact ⟨k, hk, by simp⟩
  | succ j ih =>
    intro c h h'
    have h1 : c ∈ gen (t0+j+1+1) := by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    have h1' : c ∉ gen (t0+j+1) := by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h'
    have hcard := one_nbr h1 h1'
    obtain ⟨p, hp⟩ : ((nbrs c).filter (fun d => d ∈ gen (t0+j+1))).Nonempty :=
      Finset.card_pos.1 (by omega)
    rw [Finset.mem_filter] at hp
    have hpn : p ∉ gen (t0+j) := parent_new h1 h1' hp.1 hp.2
    have hp2 : p ∈ gen (t0+1+j) := by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp.2
    obtain ⟨k, hk, hb⟩ := ih p hp2 hpn
    refine ⟨k, hk, ?_⟩
    have hd : c - p ∈ knight := (mem_nbrs p c).1 ((nbrs_symm p c).2 hp.1)
    have := oct_step hb hd
    have e : p - (((t0+1:ℕ):ℤ) • (k)) + (c - p) = c - (((t0+1:ℕ):ℤ) • (k)) := by abel
    rw [e] at this
    exact this

/-- Separation of distinct tips. -/
lemma sep {s a b : ℕ} {k k' v w : ℤ × ℤ} (hk : k ∈ knight) (hk' : k' ∈ knight) (hne : k ≠ k')
    (ha : (-2*((a:ℕ):ℤ) ≤ (v).1 ∧ (v).1 ≤ 2*((a:ℕ):ℤ) ∧ -2*((a:ℕ):ℤ) ≤ (v).2 ∧ (v).2 ≤ 2*((a:ℕ):ℤ) ∧ (v).1 + (v).2 ≤ 3*((a:ℕ):ℤ) ∧ (v).1 - (v).2 ≤ 3*((a:ℕ):ℤ) ∧ -(v).1 + (v).2 ≤ 3*((a:ℕ):ℤ) ∧ -(v).1 - (v).2 ≤ 3*((a:ℕ):ℤ))) (hb : (-2*((b:ℕ):ℤ) ≤ (w).1 ∧ (w).1 ≤ 2*((b:ℕ):ℤ) ∧ -2*((b:ℕ):ℤ) ≤ (w).2 ∧ (w).2 ≤ 2*((b:ℕ):ℤ) ∧ (w).1 + (w).2 ≤ 3*((b:ℕ):ℤ) ∧ (w).1 - (w).2 ≤ 3*((b:ℕ):ℤ) ∧ -(w).1 + (w).2 ≤ 3*((b:ℕ):ℤ) ∧ -(w).1 - (w).2 ≤ 3*((b:ℕ):ℤ))) (h : 3*(a+b) < 2*s) : (((s:ℕ):ℤ) • (k)) + v ≠ (((s:ℕ):ℤ) • (k')) + w := by
  obtain ⟨x, y⟩ := v; obtain ⟨x', y'⟩ := w
  simp only [knight, Finset.mem_insert, Finset.mem_singleton] at hk hk'
  intro heq
  have h' : 3*((a:ℤ)+b) < 2*s := by exact_mod_cast h
  dsimp only at ha hb
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp at hne heq <;> omega

/-- Cells that changed since time `s` lie in octagons around tips. -/
theorem unch (t0 : ℕ) (hE : (∀ c, c ∈ gen (t0+1) → c ∉ gen t0 → ∃ k ∈ knight, c = (((t0+1:ℕ):ℤ) • (k)))) :
    ∀ i : ℕ, ∀ c, c ∈ gen (t0+1+i) → c ∉ gen (t0+1) →
      ∃ k ∈ knight, (-2*((i:ℕ):ℤ) ≤ (c - (((t0+1:ℕ):ℤ) • (k))).1 ∧ (c - (((t0+1:ℕ):ℤ) • (k))).1 ≤ 2*((i:ℕ):ℤ) ∧ -2*((i:ℕ):ℤ) ≤ (c - (((t0+1:ℕ):ℤ) • (k))).2 ∧ (c - (((t0+1:ℕ):ℤ) • (k))).2 ≤ 2*((i:ℕ):ℤ) ∧ (c - (((t0+1:ℕ):ℤ) • (k))).1 + (c - (((t0+1:ℕ):ℤ) • (k))).2 ≤ 3*((i:ℕ):ℤ) ∧ (c - (((t0+1:ℕ):ℤ) • (k))).1 - (c - (((t0+1:ℕ):ℤ) • (k))).2 ≤ 3*((i:ℕ):ℤ) ∧ -(c - (((t0+1:ℕ):ℤ) • (k))).1 + (c - (((t0+1:ℕ):ℤ) • (k))).2 ≤ 3*((i:ℕ):ℤ) ∧ -(c - (((t0+1:ℕ):ℤ) • (k))).1 - (c - (((t0+1:ℕ):ℤ) • (k))).2 ≤ 3*((i:ℕ):ℤ)) := by
  intro i
  induction i with
  | zero => intro c h h'; exact absurd h h'
  | succ i ih =>
    intro c h h'
    by_cases hc : c ∈ gen (t0+1+i)
    · obtain ⟨k, hk, ho⟩ := ih c hc h'
      exact ⟨k, hk, oct_mono ho (Nat.le_succ i)⟩
    · have hc' : c ∉ gen (t0+(i+1)) := by rwa [show t0+(i+1) = t0+1+i by omega]
      exact confine t0 hE (i+1) c h hc'

/-- local rule. -/
lemma mem_gen_succ' (t : ℕ) (c : ℤ × ℤ) : c ∈ gen (t+1) ↔ c ∈ gen t ∨
    (c ∉ gen t ∧ ((nbrs c).filter (fun d => d ∈ gen t)).card = 1) := by
  rw [mem_gen_succ]
  constructor
  · rintro (h | ⟨_, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · right
      refine ⟨?_, h1, h2⟩
      obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < ((nbrs c).filter (fun d => d ∈ gen t)).card)
      rw [Finset.mem_filter] at hp
      exact ⟨p, hp.2, (nbrs_symm p c).2 hp.1⟩

lemma nbr_card (t : ℕ) (c : ℤ × ℤ) : ((nbrs c).filter (fun d => d ∈ gen t)).card =
    (knight.filter (fun d => c + d ∈ gen t)).card := by
  rw [nbrs, Finset.filter_image, Finset.card_image_of_injective _ (add_right_injective c)]

lemma transfer {t t' : ℕ} {c c' : ℤ × ℤ} (h0 : c ∈ gen t ↔ c' ∈ gen t')
    (hn : ∀ d ∈ knight, c + d ∈ gen t ↔ c' + d ∈ gen t') : c ∈ gen (t+1) ↔ c' ∈ gen (t'+1) := by
  rw [mem_gen_succ', mem_gen_succ', nbr_card, nbr_card, Finset.filter_congr hn, h0]

lemma stay {t0 a i : ℕ} (hE : (∀ c, c ∈ gen (t0+1) → c ∉ gen t0 → ∃ k ∈ knight, c = (((t0+1:ℕ):ℤ) • (k)))) {k v : ℤ × ℤ} (hk : k ∈ knight) (ha : (-2*((a:ℕ):ℤ) ≤ (v).1 ∧ (v).1 ≤ 2*((a:ℕ):ℤ) ∧ -2*((a:ℕ):ℤ) ≤ (v).2 ∧ (v).2 ≤ 2*((a:ℕ):ℤ) ∧ (v).1 + (v).2 ≤ 3*((a:ℕ):ℤ) ∧ (v).1 - (v).2 ≤ 3*((a:ℕ):ℤ) ∧ -(v).1 + (v).2 ≤ 3*((a:ℕ):ℤ) ∧ -(v).1 - (v).2 ≤ 3*((a:ℕ):ℤ)))
    (hni : ¬ (-2*((i:ℕ):ℤ) ≤ (v).1 ∧ (v).1 ≤ 2*((i:ℕ):ℤ) ∧ -2*((i:ℕ):ℤ) ≤ (v).2 ∧ (v).2 ≤ 2*((i:ℕ):ℤ) ∧ (v).1 + (v).2 ≤ 3*((i:ℕ):ℤ) ∧ (v).1 - (v).2 ≤ 3*((i:ℕ):ℤ) ∧ -(v).1 + (v).2 ≤ 3*((i:ℕ):ℤ) ∧ -(v).1 - (v).2 ≤ 3*((i:ℕ):ℤ))) (hs : 3*(a+i) < 2*(t0+1)) :
    (((t0+1:ℕ):ℤ) • (k)) + v ∈ gen (t0+1+i) ↔ (((t0+1:ℕ):ℤ) • (k)) + v ∈ gen (t0+1) := by
  constructor
  · intro h
    by_contra h'
    obtain ⟨k', hk', ho⟩ := unch t0 hE i _ h h'
    by_cases hkk : k = k'
    · subst hkk; simp only [add_sub_cancel_left] at ho; exact hni ho
    · exact sep hk hk' hkk ha ho hs (by abel)
  · intro h; exact gen_mono (by omega) h

lemma Qstep {t0 u0 m i : ℕ} (hEs : (∀ c, c ∈ gen (t0+1) → c ∉ gen t0 → ∃ k ∈ knight, c = (((t0+1:ℕ):ℤ) • (k)))) (hEu : (∀ c, c ∈ gen (u0+1) → c ∉ gen u0 → ∃ k ∈ knight, c = (((u0+1:ℕ):ℤ) • (k)))) (hEnv : (∀ k ∈ knight, ∀ v : ℤ × ℤ, (-2*((m:ℕ):ℤ) ≤ (v).1 ∧ (v).1 ≤ 2*((m:ℕ):ℤ) ∧ -2*((m:ℕ):ℤ) ≤ (v).2 ∧ (v).2 ≤ 2*((m:ℕ):ℤ) ∧ (v).1 + (v).2 ≤ 3*((m:ℕ):ℤ) ∧ (v).1 - (v).2 ≤ 3*((m:ℕ):ℤ) ∧ -(v).1 + (v).2 ≤ 3*((m:ℕ):ℤ) ∧ -(v).1 - (v).2 ≤ 3*((m:ℕ):ℤ)) → ((((t0+1:ℕ):ℤ) • (k)) + v ∈ gen (t0+1+0) ↔ (((u0+1:ℕ):ℤ) • (k)) + v ∈ gen (u0+1+0))))
    (hm : 3*m < t0+4) (hts : t0 ≤ u0) (hi : i+2 ≤ m) (hM : (∀ k ∈ knight, ∀ v : ℤ × ℤ, (-2*((i:ℕ):ℤ) ≤ (v).1 ∧ (v).1 ≤ 2*((i:ℕ):ℤ) ∧ -2*((i:ℕ):ℤ) ≤ (v).2 ∧ (v).2 ≤ 2*((i:ℕ):ℤ) ∧ (v).1 + (v).2 ≤ 3*((i:ℕ):ℤ) ∧ (v).1 - (v).2 ≤ 3*((i:ℕ):ℤ) ∧ -(v).1 + (v).2 ≤ 3*((i:ℕ):ℤ) ∧ -(v).1 - (v).2 ≤ 3*((i:ℕ):ℤ)) → ((((t0+1:ℕ):ℤ) • (k)) + v ∈ gen (t0+1+i) ↔ (((u0+1:ℕ):ℤ) • (k)) + v ∈ gen (u0+1+i)))) :
    (∀ k ∈ knight, ∀ v : ℤ × ℤ, (-2*((i+2:ℕ):ℤ) ≤ (v).1 ∧ (v).1 ≤ 2*((i+2:ℕ):ℤ) ∧ -2*((i+2:ℕ):ℤ) ≤ (v).2 ∧ (v).2 ≤ 2*((i+2:ℕ):ℤ) ∧ (v).1 + (v).2 ≤ 3*((i+2:ℕ):ℤ) ∧ (v).1 - (v).2 ≤ 3*((i+2:ℕ):ℤ) ∧ -(v).1 + (v).2 ≤ 3*((i+2:ℕ):ℤ) ∧ -(v).1 - (v).2 ≤ 3*((i+2:ℕ):ℤ)) → ((((t0+1:ℕ):ℤ) • (k)) + v ∈ gen (t0+1+i) ↔ (((u0+1:ℕ):ℤ) • (k)) + v ∈ gen (u0+1+i))) := by
  intro k hk v hv
  by_cases hvi : (-2*((i:ℕ):ℤ) ≤ (v).1 ∧ (v).1 ≤ 2*((i:ℕ):ℤ) ∧ -2*((i:ℕ):ℤ) ≤ (v).2 ∧ (v).2 ≤ 2*((i:ℕ):ℤ) ∧ (v).1 + (v).2 ≤ 3*((i:ℕ):ℤ) ∧ (v).1 - (v).2 ≤ 3*((i:ℕ):ℤ) ∧ -(v).1 + (v).2 ≤ 3*((i:ℕ):ℤ) ∧ -(v).1 - (v).2 ≤ 3*((i:ℕ):ℤ))
  · exact hM k hk v hvi
  · rw [stay hEs hk hv hvi (by omega), stay hEu hk hv hvi (by omega)]
    exact hEnv k hk v (oct_mono hv hi)

theorem Mthm {t0 u0 m : ℕ} (hEs : (∀ c, c ∈ gen (t0+1) → c ∉ gen t0 → ∃ k ∈ knight, c = (((t0+1:ℕ):ℤ) • (k)))) (hEu : (∀ c, c ∈ gen (u0+1) → c ∉ gen u0 → ∃ k ∈ knight, c = (((u0+1:ℕ):ℤ) • (k)))) (hEnv : (∀ k ∈ knight, ∀ v : ℤ × ℤ, (-2*((m:ℕ):ℤ) ≤ (v).1 ∧ (v).1 ≤ 2*((m:ℕ):ℤ) ∧ -2*((m:ℕ):ℤ) ≤ (v).2 ∧ (v).2 ≤ 2*((m:ℕ):ℤ) ∧ (v).1 + (v).2 ≤ 3*((m:ℕ):ℤ) ∧ (v).1 - (v).2 ≤ 3*((m:ℕ):ℤ) ∧ -(v).1 + (v).2 ≤ 3*((m:ℕ):ℤ) ∧ -(v).1 - (v).2 ≤ 3*((m:ℕ):ℤ)) → ((((t0+1:ℕ):ℤ) • (k)) + v ∈ gen (t0+1+0) ↔ (((u0+1:ℕ):ℤ) • (k)) + v ∈ gen (u0+1+0))))
    (hm : 3*m < t0+4) (hts : t0 ≤ u0) : ∀ i, i+1 ≤ m → (∀ k ∈ knight, ∀ v : ℤ × ℤ, (-2*((i:ℕ):ℤ) ≤ (v).1 ∧ (v).1 ≤ 2*((i:ℕ):ℤ) ∧ -2*((i:ℕ):ℤ) ≤ (v).2 ∧ (v).2 ≤ 2*((i:ℕ):ℤ) ∧ (v).1 + (v).2 ≤ 3*((i:ℕ):ℤ) ∧ (v).1 - (v).2 ≤ 3*((i:ℕ):ℤ) ∧ -(v).1 + (v).2 ≤ 3*((i:ℕ):ℤ) ∧ -(v).1 - (v).2 ≤ 3*((i:ℕ):ℤ)) → ((((t0+1:ℕ):ℤ) • (k)) + v ∈ gen (t0+1+i) ↔ (((u0+1:ℕ):ℤ) • (k)) + v ∈ gen (u0+1+i))) := by
  intro i
  induction i with
  | zero => intro hm1 k hk v hv; exact hEnv k hk v (oct_mono hv (Nat.zero_le m))
  | succ i ih =>
    intro hi k hk v hv
    have Q := Qstep hEs hEu hEnv hm hts (by omega) (ih (by omega))
    rw [show t0+1+(i+1) = (t0+1+i)+1 by omega, show u0+1+(i+1) = (u0+1+i)+1 by omega]
    apply transfer (Q k hk v (oct_mono hv (by omega)))
    intro d hd
    have e1 : (((t0+1:ℕ):ℤ) • (k)) + v + d = (((t0+1:ℕ):ℤ) • (k)) + (v+d) := add_assoc _ _ _
    have e2 : (((u0+1:ℕ):ℤ) • (k)) + v + d = (((u0+1:ℕ):ℤ) • (k)) + (v+d) := add_assoc _ _ _
    rw [e1, e2]
    exact Q k hk (v+d) (oct_step hv hd)

lemma decomp {t0 i : ℕ} (hE : (∀ c, c ∈ gen (t0+1) → c ∉ gen t0 → ∃ k ∈ knight, c = (((t0+1:ℕ):ℤ) • (k)))) (hs : 3*((i+1)+(i+1)) < 2*(t0+1)) :
    (gen (t0+1+i+1) \ gen (t0+1+i)).card = ∑ k ∈ knight, ((Finset.Icc (-2*((i+1:ℕ):ℤ)) (2*((i+1:ℕ):ℤ)) ×ˢ Finset.Icc (-2*((i+1:ℕ):ℤ)) (2*((i+1:ℕ):ℤ))).filter (fun v => (-2*((i+1:ℕ):ℤ) ≤ (v).1 ∧ (v).1 ≤ 2*((i+1:ℕ):ℤ) ∧ -2*((i+1:ℕ):ℤ) ≤ (v).2 ∧ (v).2 ≤ 2*((i+1:ℕ):ℤ) ∧ (v).1 + (v).2 ≤ 3*((i+1:ℕ):ℤ) ∧ (v).1 - (v).2 ≤ 3*((i+1:ℕ):ℤ) ∧ -(v).1 + (v).2 ≤ 3*((i+1:ℕ):ℤ) ∧ -(v).1 - (v).2 ≤ 3*((i+1:ℕ):ℤ)) ∧ (((t0+1:ℕ):ℤ) • (k)) + v ∈ gen (t0+1+i+1) ∧ (((t0+1:ℕ):ℤ) • (k)) + v ∉ gen (t0+1+i))).card := by
  have heq : gen (t0+1+i+1) \ gen (t0+1+i) =
      knight.biUnion (fun k => ((Finset.Icc (-2*((i+1:ℕ):ℤ)) (2*((i+1:ℕ):ℤ)) ×ˢ Finset.Icc (-2*((i+1:ℕ):ℤ)) (2*((i+1:ℕ):ℤ))).filter (fun v => (-2*((i+1:ℕ):ℤ) ≤ (v).1 ∧ (v).1 ≤ 2*((i+1:ℕ):ℤ) ∧ -2*((i+1:ℕ):ℤ) ≤ (v).2 ∧ (v).2 ≤ 2*((i+1:ℕ):ℤ) ∧ (v).1 + (v).2 ≤ 3*((i+1:ℕ):ℤ) ∧ (v).1 - (v).2 ≤ 3*((i+1:ℕ):ℤ) ∧ -(v).1 + (v).2 ≤ 3*((i+1:ℕ):ℤ) ∧ -(v).1 - (v).2 ≤ 3*((i+1:ℕ):ℤ)) ∧ (((t0+1:ℕ):ℤ) • (k)) + v ∈ gen (t0+1+i+1) ∧ (((t0+1:ℕ):ℤ) • (k)) + v ∉ gen (t0+1+i))).image (fun v => (((t0+1:ℕ):ℤ) • (k)) + v)) := by
    ext c
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨h, h'⟩
      have h1 : c ∈ gen (t0+1+(i+1)) := by rwa [← Nat.add_assoc]
      have h1' : c ∉ gen (t0+(i+1)) := by rwa [show t0+(i+1) = t0+1+i by omega]
      obtain ⟨k, hk, ho⟩ := confine t0 hE (i+1) c h1 h1'
      have e : (((t0+1:ℕ):ℤ) • (k)) + (c - (((t0+1:ℕ):ℤ) • (k))) = c := by abel
      refine ⟨k, hk, c - (((t0+1:ℕ):ℤ) • (k)), ⟨?_, ho, ?_, ?_⟩, e⟩
      · simp only [Finset.mem_product, Finset.mem_Icc]; omega
      · rw [e]; exact h
      · rw [e]; exact h'
    · rintro ⟨k, hk, v, ⟨_, _, h1, h2⟩, rfl⟩
      exact ⟨h1, h2⟩
  rw [heq, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro k _
    exact Finset.card_image_of_injective _ (add_right_injective _)
  · intro k hk k' hk' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc hc'
    simp only [Finset.mem_image, Finset.mem_filter] at hc hc'
    obtain ⟨v, ⟨_, hv, _⟩, rfl⟩ := hc
    obtain ⟨w, ⟨_, hw, _⟩, he⟩ := hc'
    exact sep hk hk' hne hv hw hs he.symm

/-- Conditional comparison of the birth counts at times `s+i+1` and `S+i+1`. -/
theorem compare {t0 u0 m : ℕ} (hEs : (∀ c, c ∈ gen (t0+1) → c ∉ gen t0 → ∃ k ∈ knight, c = (((t0+1:ℕ):ℤ) • (k)))) (hEu : (∀ c, c ∈ gen (u0+1) → c ∉ gen u0 → ∃ k ∈ knight, c = (((u0+1:ℕ):ℤ) • (k)))) (hEnv : (∀ k ∈ knight, ∀ v : ℤ × ℤ, (-2*((m:ℕ):ℤ) ≤ (v).1 ∧ (v).1 ≤ 2*((m:ℕ):ℤ) ∧ -2*((m:ℕ):ℤ) ≤ (v).2 ∧ (v).2 ≤ 2*((m:ℕ):ℤ) ∧ (v).1 + (v).2 ≤ 3*((m:ℕ):ℤ) ∧ (v).1 - (v).2 ≤ 3*((m:ℕ):ℤ) ∧ -(v).1 + (v).2 ≤ 3*((m:ℕ):ℤ) ∧ -(v).1 - (v).2 ≤ 3*((m:ℕ):ℤ)) → ((((t0+1:ℕ):ℤ) • (k)) + v ∈ gen (t0+1+0) ↔ (((u0+1:ℕ):ℤ) • (k)) + v ∈ gen (u0+1+0))))
    (hm : 3*m < t0+4) (hts : t0 ≤ u0) (i : ℕ) (hi : i+2 ≤ m) :
    (gen (t0+1+i+1) \ gen (t0+1+i)).card = (gen (u0+1+i+1) \ gen (u0+1+i)).card := by
  rw [decomp hEs (by omega), decomp hEu (by omega)]
  apply Finset.sum_congr rfl
  intro k hk
  have M := Mthm hEs hEu hEnv hm hts (i+1) (by omega)
  have Q := Qstep hEs hEu hEnv hm hts hi (Mthm hEs hEu hEnv hm hts i (by omega))
  refine congrArg Finset.card (Finset.filter_congr (fun v _ => ?_))
  have hM := M k hk v
  rw [show t0+1+(i+1) = t0+1+i+1 by omega, show u0+1+(i+1) = u0+1+i+1 by omega] at hM
  constructor
  · rintro ⟨hv, h1, h2⟩
    exact ⟨hv, (hM hv).1 h1, fun h => h2 ((Q k hk v (oct_mono hv (by omega))).2 h)⟩
  · rintro ⟨hv, h1, h2⟩
    exact ⟨hv, (hM hv).2 h1, fun h => h2 ((Q k hk v (oct_mono hv (by omega))).1 h)⟩

lemma b_eq (t : ℕ) : b (t + 2) = (gen (t+1) \ gen t).card / 8 := by
  simp only [b]
  rw [show t+2-1 = t+1 by omega, show t+2-2 = t by omega,
    Finset.card_sdiff_of_subset (gen_mono_succ t)]

lemma tip_inj (t0 : ℕ) : Function.Injective (fun k : ℤ × ℤ => (((t0+1:ℕ):ℤ) • (k))) := by
  intro x y h
  simp only [Prod.smul_def, smul_eq_mul, Prod.mk.injEq] at h
  have hs : ((t0+1 : ℕ) : ℤ) ≠ 0 := by positivity
  exact Prod.ext (mul_left_cancel₀ hs h.1) (mul_left_cancel₀ hs h.2)

lemma tips_of (h1 : H1) (n t0 : ℕ) (ht : 2^n = t0+1) : (∀ c, c ∈ gen (t0+1) → c ∉ gen t0 → ∃ k ∈ knight, c = (((t0+1:ℕ):ℤ) • (k))) := by
  intro c h h'
  have e := h1 n
  rw [ht, Nat.add_sub_cancel] at e
  have hc : c ∈ gen (t0+1) \ gen t0 := Finset.mem_sdiff.2 ⟨h, h'⟩
  rw [e, Finset.mem_image] at hc
  obtain ⟨k, hk, rfl⟩ := hc
  exact ⟨k, hk, rfl⟩

lemma row_zero (h1 : H1) (n : ℕ) : row n 0 = 1 := by
  obtain ⟨t0, ht⟩ : ∃ t0, 2^n = t0+1 := ⟨2^n - 1, by have := Nat.one_le_two_pow (n := n); omega⟩
  have e := h1 n
  rw [ht, Nat.add_sub_cancel] at e
  simp only [row]
  rw [ht, show t0+1+1+0 = t0+2 by omega, b_eq, e,
    Finset.card_image_of_injective _ (tip_inj t0)]
  rfl

theorem main : H1 → H2 → H3 → OMA.R_oeis_a322051_R1.H1 := by
  intro h1 h2 h3 n j hj
  obtain ⟨t0, ht0⟩ : ∃ t0, 2^n = t0+1 :=
    ⟨2^n - 1, by have := Nat.one_le_two_pow (n := n); omega⟩
  obtain ⟨u0, hu0⟩ : ∃ u0, 2^(n+1) = u0+1 :=
    ⟨2^(n+1) - 1, by have := Nat.one_le_two_pow (n := n+1); omega⟩
  have hsS : u0 + 1 = 2 * (t0 + 1) := by rw [← hu0, ← ht0, pow_succ]; ring
  rcases j with _ | i
  · rw [row_zero h1 n, row_zero h1 (n+1)]
  · by_cases h33 : n = 3 ∧ i = 2
    · obtain ⟨rfl, rfl⟩ := h33; exact h3
    · have hm : i + 2 ≤ (2^n + 2) / 3 := by
        by_cases hn : n = 3
        · subst hn; simp at hj h33 ⊢; omega
        · rw [if_neg hn] at hj; omega
      have hn2 : 2 ≤ n := by
        by_contra hlt
        interval_cases n <;> simp at hm
      have hEnv : (∀ k ∈ knight, ∀ v : ℤ × ℤ, (-2*(((2^n + 2) / 3:ℕ):ℤ) ≤ (v).1 ∧ (v).1 ≤ 2*(((2^n + 2) / 3:ℕ):ℤ) ∧ -2*(((2^n + 2) / 3:ℕ):ℤ) ≤ (v).2 ∧ (v).2 ≤ 2*(((2^n + 2) / 3:ℕ):ℤ) ∧ (v).1 + (v).2 ≤ 3*(((2^n + 2) / 3:ℕ):ℤ) ∧ (v).1 - (v).2 ≤ 3*(((2^n + 2) / 3:ℕ):ℤ) ∧ -(v).1 + (v).2 ≤ 3*(((2^n + 2) / 3:ℕ):ℤ) ∧ -(v).1 - (v).2 ≤ 3*(((2^n + 2) / 3:ℕ):ℤ)) → ((((t0+1:ℕ):ℤ) • (k)) + v ∈ gen (t0+1+0) ↔ (((u0+1:ℕ):ℤ) • (k)) + v ∈ gen (u0+1+0))) := by
        intro k hk v hv
        have := h2 n hn2 k hk v hv
        rw [ht0, hu0] at this
        exact this
      have hc := compare (tips_of h1 n t0 ht0) (tips_of h1 (n+1) u0 hu0) hEnv
        (by rw [ht0]; omega) (by omega) i (by rw [ht0] at hm; omega)
      simp only [row]
      rw [ht0, hu0, show t0+1+1+(i+1) = (t0+1+i)+2 by omega,
        show u0+1+1+(i+1) = (u0+1+i)+2 by omega, b_eq, b_eq, hc]

end OMA.R_oeis_a322051_R1_H1_R2

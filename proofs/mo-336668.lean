import OMAStatements.S_mo_336668

open OMA.S_mo_336668
open Filter Set

def moEven (i : ℕ) : ℕ+ :=
  ⟨2 ^ (2 * i), by positivity⟩

def moOdd (i : ℕ) : ℕ+ :=
  ⟨2 ^ (2 * i + 1), by positivity⟩

def moBand (k : ℕ) : Set ℕ+ :=
  {x | 2 ^ k ≤ (x : ℕ) ∧ (x : ℕ) < 2 ^ (k + 1)}

lemma moBand_disjoint (k l : ℕ) (h : k < l) :
    Disjoint (moBand k) (moBand l) := by
  rw [Set.disjoint_left]
  intro x hx hy
  exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : k + 1 ≤ l)).trans hy.1)) hx.2

lemma moEven_mem (i j : ℕ) (h : j < i) :
    moEven i + moOdd j ∈ moBand (2 * i) := by
  change 2 ^ (2 * i) ≤ 2 ^ (2 * i) + 2 ^ (2 * j + 1) ∧
    2 ^ (2 * i) + 2 ^ (2 * j + 1) < 2 ^ (2 * i + 1)
  have hh : 2 ^ (2 * j + 1) < (2 : ℕ) ^ (2 * i) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  rw [pow_succ]
  omega

lemma moOdd_mem (i j : ℕ) (h : i ≤ j) :
    moEven i + moOdd j ∈ moBand (2 * j + 1) := by
  change 2 ^ (2 * j + 1) ≤ 2 ^ (2 * i) + 2 ^ (2 * j + 1) ∧
    2 ^ (2 * i) + 2 ^ (2 * j + 1) < 2 ^ ((2 * j + 1) + 1)
  have hh : 2 ^ (2 * i) < (2 : ℕ) ^ (2 * j + 1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  constructor
  · exact Nat.le_add_left _ _
  · calc
      _ < 2 ^ (2 * j + 1) + 2 ^ (2 * j + 1) := Nat.add_lt_add_right hh _
      _ = _ := by rw [pow_succ (2 : ℕ) (2 * j + 1), Nat.mul_two]

lemma moTail (k : ℕ) : {i : ℕ | k ≤ i} ∈ (Ultrafilter.of (atTop : Filter ℕ)) := by
  exact Ultrafilter.of_le (atTop : Filter ℕ) (mem_atTop_sets.mpr ⟨k, fun _ h => h⟩)

lemma moBind {α β : Type} (p : Ultrafilter α) (f : α → Ultrafilter β) (s : Set β) :
    s ∈ p.bind f ↔ {i | s ∈ f i} ∈ p := by
  rfl

lemma moMap {α β : Type} (p : Ultrafilter α) (f : α → β) (s : Set β) :
    s ∈ p.map f ↔ f ⁻¹' s ∈ p := by
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_336668.main := by
  let u : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  let A : Set ℕ+ := {x | ∃ l : ℕ, x ∈ moBand (2 * l + 1)}
  refine ⟨u.map moEven, u.map moOdd, ?_⟩
  have hA : A ∈ (u.map moEven).bind (fun n => (u.map moOdd).map (fun m => n + m)) := by
    rw [moBind, moMap]
    change {i : ℕ | A ∈ (u.map moOdd).map (fun m => moEven i + m)} ∈ u
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro i _
    change A ∈ (u.map moOdd).map (fun m => moEven i + m)
    rw [moMap, moMap]
    refine Filter.mem_of_superset (moTail i) ?_
    intro j hj
    exact ⟨j, moOdd_mem i j hj⟩
  have hAc : Aᶜ ∈ (u.map moOdd).bind (fun m => (u.map moEven).map (fun n => n + m)) := by
    rw [moBind, moMap]
    change {j : ℕ | Aᶜ ∈ (u.map moEven).map (fun n => n + moOdd j)} ∈ u
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro j _
    change Aᶜ ∈ (u.map moEven).map (fun n => n + moOdd j)
    rw [moMap, moMap]
    refine Filter.mem_of_superset (moTail (j + 1)) ?_
    intro i hi
    change ¬ (∃ l : ℕ, moEven i + moOdd j ∈ moBand (2 * l + 1))
    rintro ⟨l, hl⟩
    have he := moEven_mem i j (show j < i from hi)
    rcases lt_or_gt_of_ne (show 2 * i ≠ 2 * l + 1 by omega) with h | h
    · exact Set.disjoint_left.mp (moBand_disjoint _ _ h) he hl
    · exact Set.disjoint_left.mp (moBand_disjoint _ _ h) hl he
  intro heq
  rw [heq] at hA
  obtain ⟨x, hx, hxc⟩ := Filter.nonempty_of_mem (Filter.inter_mem hA hAc)
  exact hxc hx

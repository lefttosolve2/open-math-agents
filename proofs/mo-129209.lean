import OMAStatements.S_mo_129209

/-!
# MathOverflow 129209: balanced configurations of the optimal Tower of Hanoi solution

Source: https://mathoverflow.net/questions/129209
Credit: @wadimiusz
Statement formalization: Sudharsan Rajendiran.

For a configuration on the optimal path, record for every disk (largest first) the rod that is
auxiliary in the subproblem of that disk, and finally the auxiliary rod of the empty subproblem.
Consecutive auxiliary rods differ, and each disk lies on the rod opposite to the edge between two
consecutive auxiliary rods. So the configurations are exactly the walks on the triangle of rods
that start at the auxiliary rod, and the number of disks on rod `r` is the number of steps of the
walk along the edge opposite `r`. If each of the three edges is used `k` times in `3k` steps,
counting the visits of every vertex shows that the walk is closed and visits every vertex `k`
times: it is a cyclic colouring of `3k` balls, `k` of each colour, with no two neighbours alike.
-/

namespace H129209

open Finset OMA.S_mo_129209

/-- Consecutive values differ. -/
abbrev AdjOK {n : ℕ} (g : Fin (n + 1) → Fin 3) : Prop := ∀ i : Fin n, g i.castSucc ≠ g i.succ

/-- The number of steps of the walk `g` along the edge opposite `r`. -/
def E {n : ℕ} (g : Fin (n + 1) → Fin 3) (r : Fin 3) : ℕ :=
  ∑ i : Fin n, if g i.castSucc ≠ r ∧ g i.succ ≠ r then 1 else 0

/-- The edge counts of a walk. -/
def T {n : ℕ} (g : Fin (n + 1) → Fin 3) : ℕ × ℕ × ℕ := (E g 0, E g 1, E g 2)

/-- Walks with `n` steps starting at `v`. -/
def Walks (n : ℕ) (v : Fin 3) : Finset (Fin (n + 1) → Fin 3) :=
  univ.filter fun g => g 0 = v ∧ AdjOK g

/-- The number of walks with `n` steps from `v` with edge counts `x`. -/
def HW (n : ℕ) (v : Fin 3) (x : ℕ × ℕ × ℕ) : ℕ := #((Walks n v).filter fun g => T g = x)

lemma E_perm {n : ℕ} (σ : Equiv.Perm (Fin 3)) (g : Fin (n + 1) → Fin 3) (r : Fin 3) :
    E (σ ∘ g) (σ r) = E g r := by
  unfold E
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, σ.injective.ne_iff]

/-- Relabelling the rods by `σ`. -/
lemma HW_perm (n : ℕ) (σ : Equiv.Perm (Fin 3)) (v : Fin 3) (x : ℕ × ℕ × ℕ) :
    HW n (σ v) x = #((Walks n v).filter fun g => T (σ ∘ g) = x) := by
  unfold HW Walks
  refine Finset.card_nbij' (fun g => σ.symm ∘ g) (fun g => σ ∘ g) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hg ⊢
    exact ⟨⟨by simp [hg.1.1], fun i => by simpa using hg.1.2 i⟩,
      by simpa [Function.comp_def] using hg.2⟩
  · intro g hg
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hg ⊢
    exact ⟨⟨by simp [hg.1.1], fun i => by simpa using hg.1.2 i⟩, hg.2⟩
  · intro g _
    funext i
    simp
  · intro g _
    funext i
    simp

lemma T_swap12 {n : ℕ} (g : Fin (n + 1) → Fin 3) :
    T (Equiv.swap (1 : Fin 3) 2 ∘ g) = (E g 0, E g 2, E g 1) := by
  have h0 := E_perm (Equiv.swap (1 : Fin 3) 2) g 0
  have h1 := E_perm (Equiv.swap (1 : Fin 3) 2) g 2
  have h2 := E_perm (Equiv.swap (1 : Fin 3) 2) g 1
  simp only [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide,
    show Equiv.swap (1 : Fin 3) 2 2 = 1 by decide,
    show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide] at h0 h1 h2
  simp [T, h0, h1, h2]

lemma T_swap02 {n : ℕ} (g : Fin (n + 1) → Fin 3) :
    T (Equiv.swap (0 : Fin 3) 2 ∘ g) = (E g 2, E g 1, E g 0) := by
  have h0 := E_perm (Equiv.swap (0 : Fin 3) 2) g 2
  have h1 := E_perm (Equiv.swap (0 : Fin 3) 2) g 1
  have h2 := E_perm (Equiv.swap (0 : Fin 3) 2) g 0
  simp only [show Equiv.swap (0 : Fin 3) 2 2 = 0 by decide,
    show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide,
    show Equiv.swap (0 : Fin 3) 2 0 = 2 by decide] at h0 h1 h2
  simp [T, h0, h1, h2]

lemma HW_one (n : ℕ) (a b c : ℕ) : HW n 1 (a, b, c) = HW n 2 (a, c, b) := by
  have := HW_perm n (Equiv.swap (1 : Fin 3) 2) 2 (a, b, c)
  rw [show Equiv.swap (1 : Fin 3) 2 2 = 1 by decide] at this
  rw [this, HW]
  congr 1
  refine Finset.filter_congr fun g _ => ?_
  rw [T_swap12, T]
  simp only [Prod.mk.injEq]
  tauto

lemma HW_zero (n : ℕ) (a b c : ℕ) : HW n 0 (a, b, c) = HW n 2 (c, b, a) := by
  have := HW_perm n (Equiv.swap (0 : Fin 3) 2) 2 (a, b, c)
  rw [show Equiv.swap (0 : Fin 3) 2 2 = 0 by decide] at this
  rw [this, HW]
  congr 1
  refine Finset.filter_congr fun g _ => ?_
  rw [T_swap02, T]
  simp only [Prod.mk.injEq]
  tauto

/-! ### Prepending a step -/

lemma E_cons {n : ℕ} (v : Fin 3) (h : Fin (n + 1) → Fin 3) (r : Fin 3) :
    E (Fin.cons v h : Fin (n + 2) → Fin 3) r =
      (if v ≠ r ∧ h 0 ≠ r then 1 else 0) + E h r := by
  unfold E
  rw [Fin.sum_univ_succ]
  congr 1

lemma adj_cons {n : ℕ} (v : Fin 3) (h : Fin (n + 1) → Fin 3) :
    AdjOK (Fin.cons v h : Fin (n + 2) → Fin 3) ↔ v ≠ h 0 ∧ AdjOK h := by
  unfold AdjOK
  rw [Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, ← Fin.succ_castSucc, Fin.cons_succ]

/-- Walks from `2` with `n + 1` steps, split by their second vertex. -/
lemma HW_succ (n : ℕ) (x : ℕ × ℕ × ℕ) :
    HW (n + 1) 2 x =
      #((Walks n 1).filter fun h => T (Fin.cons 2 h : Fin (n + 2) → Fin 3) = x) +
      #((Walks n 0).filter fun h => T (Fin.cons 2 h : Fin (n + 2) → Fin 3) = x) := by
  unfold HW
  rw [← Finset.card_filter_add_card_filter_not (fun g : Fin (n + 2) → Fin 3 => g 1 = 1)]
  congr 1
  · refine Finset.card_nbij' (fun g => Fin.tail g) (fun h => Fin.cons 2 h) ?_ ?_ ?_ ?_
    · intro g hg
      simp only [Walks, mem_coe, mem_filter, mem_univ, true_and] at hg ⊢
      obtain ⟨⟨⟨h0, hadj⟩, hT⟩, h1⟩ := hg
      have hg' : g = Fin.cons 2 (Fin.tail g) := by rw [← h0, Fin.cons_self_tail]
      rw [hg', adj_cons] at hadj
      refine ⟨⟨by simpa [Fin.tail] using h1, hadj.2⟩, ?_⟩
      rw [← hT, ← h0, Fin.cons_self_tail]
    · intro h hh
      simp only [Walks, mem_coe, mem_filter, mem_univ, true_and] at hh ⊢
      obtain ⟨⟨h0, hadj⟩, hT⟩ := hh
      refine ⟨⟨⟨by simp, (adj_cons 2 h).mpr ⟨by rw [h0]; decide, hadj⟩⟩, hT⟩, ?_⟩
      rw [show (1 : Fin (n + 2)) = Fin.succ 0 from Fin.succ_zero_eq_one.symm, Fin.cons_succ, h0]
    · intro g hg
      simp only [Walks, mem_coe, mem_filter, mem_univ, true_and] at hg
      show Fin.cons 2 (Fin.tail g) = g
      rw [← hg.1.1.1, Fin.cons_self_tail]
    · intro h _
      exact Fin.tail_cons _ _
  · refine Finset.card_nbij' (fun g => Fin.tail g) (fun h => Fin.cons 2 h) ?_ ?_ ?_ ?_
    · intro g hg
      simp only [Walks, mem_coe, mem_filter, mem_univ, true_and] at hg ⊢
      obtain ⟨⟨⟨h0, hadj⟩, hT⟩, h1⟩ := hg
      have hg' : g = Fin.cons 2 (Fin.tail g) := by rw [← h0, Fin.cons_self_tail]
      rw [hg', adj_cons] at hadj
      refine ⟨⟨?_, hadj.2⟩, ?_⟩
      · have h2 : Fin.tail g 0 ≠ 2 := fun e => hadj.1 e.symm
        have h1' : Fin.tail g 0 ≠ 1 := by simpa [Fin.tail] using h1
        have key : ∀ z : Fin 3, z ≠ 2 → z ≠ 1 → z = 0 := by decide
        exact key _ h2 h1'
      · rw [← hT, ← h0, Fin.cons_self_tail]
    · intro h hh
      simp only [Walks, mem_coe, mem_filter, mem_univ, true_and] at hh ⊢
      obtain ⟨⟨h0, hadj⟩, hT⟩ := hh
      refine ⟨⟨⟨by simp, (adj_cons 2 h).mpr ⟨by rw [h0]; decide, hadj⟩⟩, hT⟩, ?_⟩
      rw [show (1 : Fin (n + 2)) = Fin.succ 0 from Fin.succ_zero_eq_one.symm, Fin.cons_succ, h0]
      decide
    · intro g hg
      simp only [Walks, mem_coe, mem_filter, mem_univ, true_and] at hg
      show Fin.cons 2 (Fin.tail g) = g
      rw [← hg.1.1.1, Fin.cons_self_tail]
    · intro h _
      exact Fin.tail_cons _ _

lemma T_cons_one {n : ℕ} (h : Fin (n + 1) → Fin 3) (h0 : h 0 = 1) :
    T (Fin.cons 2 h : Fin (n + 2) → Fin 3) = (E h 0 + 1, E h 1, E h 2) := by
  simp only [T, E_cons, h0]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega

lemma T_cons_zero {n : ℕ} (h : Fin (n + 1) → Fin 3) (h0 : h 0 = 0) :
    T (Fin.cons 2 h : Fin (n + 2) → Fin 3) = (E h 0, E h 1 + 1, E h 2) := by
  simp only [T, E_cons, h0]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega

/-! ### The Hanoi states are the walks -/

lemma count_map_f1 (L : List (ℕ × ℕ × ℕ)) (a b c : ℕ) :
    (L.map fun t => (t.1 + 1, t.2.2, t.2.1)).count (a, b, c) =
      if a = 0 then 0 else L.count (a - 1, c, b) := by
  split_ifs with ha
  · rw [List.count_eq_zero]
    simp only [List.mem_map, not_exists, not_and]
    intro t _ ht
    simp only [Prod.mk.injEq] at ht
    omega
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have hf : Function.Injective fun t : ℕ × ℕ × ℕ => (t.1 + 1, t.2.2, t.2.1) := by
      intro s t hst
      simp only [Prod.mk.injEq] at hst
      ext <;> omega
    calc (L.map fun t => (t.1 + 1, t.2.2, t.2.1)).count (a' + 1, b, c)
        = (L.map fun t => (t.1 + 1, t.2.2, t.2.1)).count
            ((fun t : ℕ × ℕ × ℕ => (t.1 + 1, t.2.2, t.2.1)) (a', c, b)) := rfl
      _ = L.count (a', c, b) := List.count_map_of_injective _ _ hf _
      _ = L.count (a' + 1 - 1, c, b) := by simp

lemma count_map_f2 (L : List (ℕ × ℕ × ℕ)) (a b c : ℕ) :
    (L.map fun t => (t.2.2, t.2.1 + 1, t.1)).count (a, b, c) =
      if b = 0 then 0 else L.count (c, b - 1, a) := by
  split_ifs with hb
  · rw [List.count_eq_zero]
    simp only [List.mem_map, not_exists, not_and]
    intro t _ ht
    simp only [Prod.mk.injEq] at ht
    omega
  · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hf : Function.Injective fun t : ℕ × ℕ × ℕ => (t.2.2, t.2.1 + 1, t.1) := by
      intro s t hst
      simp only [Prod.mk.injEq] at hst
      ext <;> omega
    calc (L.map fun t => (t.2.2, t.2.1 + 1, t.1)).count (a, b' + 1, c)
        = (L.map fun t => (t.2.2, t.2.1 + 1, t.1)).count
            ((fun t : ℕ × ℕ × ℕ => (t.2.2, t.2.1 + 1, t.1)) (c, b', a)) := rfl
      _ = L.count (c, b', a) := List.count_map_of_injective _ _ hf _
      _ = L.count (c, b' + 1 - 1, a) := by simp

lemma filter_shift_one (n : ℕ) (a b c : ℕ) :
    #((Walks n 1).filter fun h => T (Fin.cons 2 h : Fin (n + 2) → Fin 3) = (a, b, c)) =
      if a = 0 then 0 else HW n 1 (a - 1, b, c) := by
  have e : ((Walks n 1).filter fun h => T (Fin.cons 2 h : Fin (n + 2) → Fin 3) = (a, b, c)) =
      (Walks n 1).filter fun h => (E h 0 + 1, E h 1, E h 2) = (a, b, c) := by
    refine Finset.filter_congr fun h hh => ?_
    simp only [Walks, mem_filter] at hh
    rw [T_cons_one h hh.2.1]
  rw [e, HW]
  split_ifs with ha
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro h _ hT
    simp only [Prod.mk.injEq] at hT
    omega
  · congr 1
    refine Finset.filter_congr fun h _ => ?_
    simp only [T, Prod.mk.injEq]
    omega

lemma filter_shift_zero (n : ℕ) (a b c : ℕ) :
    #((Walks n 0).filter fun h => T (Fin.cons 2 h : Fin (n + 2) → Fin 3) = (a, b, c)) =
      if b = 0 then 0 else HW n 0 (a, b - 1, c) := by
  have e : ((Walks n 0).filter fun h => T (Fin.cons 2 h : Fin (n + 2) → Fin 3) = (a, b, c)) =
      (Walks n 0).filter fun h => (E h 0, E h 1 + 1, E h 2) = (a, b, c) := by
    refine Finset.filter_congr fun h hh => ?_
    simp only [Walks, mem_filter] at hh
    rw [T_cons_zero h hh.2.1]
  rw [e, HW]
  split_ifs with hb
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro h _ hT
    simp only [Prod.mk.injEq] at hT
    omega
  · congr 1
    refine Finset.filter_congr fun h _ => ?_
    simp only [T, Prod.mk.injEq]
    omega

lemma HW_base (x : ℕ × ℕ × ℕ) : HW 0 2 x = if x = (0, 0, 0) then 1 else 0 := by
  have hW : Walks 0 2 = {fun _ => 2} := by
    ext g
    simp only [Walks, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨h0, _⟩
      funext i
      rw [Fin.fin_one_eq_zero i, h0]
    · rintro rfl
      exact ⟨rfl, fun i => i.elim0⟩
  rw [HW, hW, Finset.filter_singleton]
  have hT : T (fun _ : Fin 1 => (2 : Fin 3)) = (0, 0, 0) := by
    simp only [T, E, Fin.sum_univ_zero]
  rw [hT]
  by_cases hx : x = (0, 0, 0)
  · subst hx
    simp
  · rw [if_neg (Ne.symm hx), if_neg hx, Finset.card_empty]

lemma hanoi_eq (n : ℕ) (x : ℕ × ℕ × ℕ) : (hanoiStates n).count x = HW n 2 x := by
  induction n generalizing x with
  | zero =>
    rw [HW_base]
    simp only [hanoiStates, List.count_cons, List.count_nil, zero_add]
    by_cases hx : x = (0, 0, 0)
    · simp [hx]
    · simp [hx, Ne.symm hx]
  | succ n ih =>
    obtain ⟨a, b, c⟩ := x
    rw [hanoiStates, List.count_append, count_map_f1, count_map_f2, HW_succ,
      filter_shift_one, filter_shift_zero, HW_one, HW_zero, ih, ih]

/-! ### Counting visits -/

/-- Visits of `r` at positions `0, …, m - 1`. -/
def A {m : ℕ} (g : Fin (m + 1) → Fin 3) (r : Fin 3) : ℕ :=
  ∑ i : Fin m, if g i.castSucc = r then 1 else 0

/-- Visits of `r` at positions `1, …, m`. -/
def B {m : ℕ} (g : Fin (m + 1) → Fin 3) (r : Fin 3) : ℕ :=
  ∑ i : Fin m, if g i.succ = r then 1 else 0

lemma EAB {m : ℕ} (g : Fin (m + 1) → Fin 3) (hg : AdjOK g) (r : Fin 3) :
    E g r + A g r + B g r = m := by
  unfold E A B
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (by simp : ∑ _i : Fin m, (1 : ℕ) = m)
  have := hg i
  split_ifs <;> simp_all

lemma AB {m : ℕ} (g : Fin (m + 1) → Fin 3) (r : Fin 3) :
    A g r + (if g (Fin.last m) = r then 1 else 0) = (if g 0 = r then 1 else 0) + B g r := by
  have h1 := Fin.sum_univ_castSucc (fun j : Fin (m + 1) => if g j = r then 1 else 0)
  have h2 := Fin.sum_univ_succ (fun j : Fin (m + 1) => if g j = r then 1 else 0)
  unfold A B
  rw [← h1, h2]

lemma closed {m K : ℕ} (hm : m = 3 * K) (g : Fin (m + 1) → Fin 3) (hg : AdjOK g)
    (hE : ∀ r, E g r = K) : g (Fin.last m) = g 0 ∧ ∀ r, A g r = K := by
  have key : ∀ r, (if g (Fin.last m) = r then 1 else 0) = (if g 0 = r then 1 else 0) ∧
      A g r = K := by
    intro r
    have h1 := EAB g hg r
    have h2 := AB g r
    rw [hE r] at h1
    split_ifs at h2 ⊢ <;> omega
  refine ⟨?_, fun r => (key r).2⟩
  have h1 := (key (g 0)).1
  rw [if_pos rfl] at h1
  by_contra hne
  rw [if_neg hne] at h1
  exact absurd h1 (by norm_num)

/-! ### Closed walks and cyclic colourings -/

lemma val_add_one' {m : ℕ} [NeZero m] (hm : 1 < m) (i : Fin m) :
    ((i + 1 : Fin m) : ℕ) = if (i : ℕ) + 1 = m then 0 else (i : ℕ) + 1 := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hm]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma init_add_one {m : ℕ} [NeZero m] (hm : 1 < m) (g : Fin (m + 1) → Fin 3)
    (hc : g (Fin.last m) = g 0) (i : Fin m) :
    Fin.init g (i + 1) = g i.succ := by
  show g (i + 1).castSucc = g i.succ
  by_cases h : (i : ℕ) + 1 = m
  · have e1 : (i + 1 : Fin m).castSucc = 0 := by
      ext
      simp [val_add_one' hm, h]
    have e2 : i.succ = Fin.last m := by
      ext
      simp [h]
    rw [e1, e2, hc]
  · congr 1
    ext
    simp [val_add_one' hm, h]

lemma snoc_add_one {m : ℕ} [NeZero m] (hm : 1 < m) (w : Fin m → Fin 3) (i : Fin m) :
    (Fin.snoc w (w 0) : Fin (m + 1) → Fin 3) i.succ = w (i + 1) := by
  have := init_add_one hm (Fin.snoc w (w 0) : Fin (m + 1) → Fin 3)
    (by rw [Fin.snoc_last, ← Fin.castSucc_zero (n := m), Fin.snoc_castSucc]) i
  rw [Fin.init_snoc] at this
  exact this.symm

lemma walks_eq_balls (k : ℕ) :
    HW (3 * k + 3) 0 (k + 1, k + 1, k + 1) = balls k := by
  have hm1 : 1 < 3 * k + 3 := by omega
  unfold HW balls
  symm
  refine Finset.card_nbij' (fun w => Fin.snoc w (w 0)) (fun g => Fin.init g) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Walks, mem_coe, mem_filter, mem_univ, true_and] at hw ⊢
    obtain ⟨h0, hcount, hcyc⟩ := hw
    set g : Fin (3 * k + 3 + 1) → Fin 3 := Fin.snoc w (w 0) with hgdef
    have hg0 : g 0 = w 0 := by
      rw [hgdef, ← Fin.castSucc_zero (n := 3 * k + 3), Fin.snoc_castSucc]
    have hglast : g (Fin.last _) = w 0 := by rw [hgdef, Fin.snoc_last]
    have hadj : AdjOK g := by
      intro i
      rw [hgdef, Fin.snoc_castSucc, snoc_add_one hm1]
      exact hcyc i
    have hA : ∀ r, A g r = k + 1 := by
      intro r
      rw [← hcount r, Finset.card_filter]
      unfold A
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hgdef, Fin.snoc_castSucc]
    have hE : ∀ r, E g r = k + 1 := by
      intro r
      have h1 := EAB g hadj r
      have h2 := AB g r
      rw [hglast, hg0, hA r] at h2
      rw [hA r] at h1
      split_ifs at h2 <;> omega
    exact ⟨⟨hg0.trans h0, hadj⟩, by simp [T, hE]⟩
  · intro g hg
    simp only [Walks, mem_coe, mem_filter, mem_univ, true_and] at hg ⊢
    obtain ⟨⟨h0, hadj⟩, hT⟩ := hg
    simp only [T, Prod.mk.injEq] at hT
    have hE : ∀ r, E g r = k + 1 := by
      intro r
      fin_cases r
      · exact hT.1
      · exact hT.2.1
      · exact hT.2.2
    obtain ⟨hc, hA⟩ := closed (K := k + 1) (by ring) g hadj hE
    refine ⟨by show g (Fin.castSucc 0) = 0; rw [Fin.castSucc_zero, h0], fun j => ?_, fun i => ?_⟩
    · rw [← hA j, Finset.card_filter]
      rfl
    · rw [init_add_one hm1 g hc]
      exact hadj i
  · intro w _
    exact Fin.init_snoc _ _
  · intro g hg
    simp only [Walks, mem_coe, mem_filter, mem_univ, true_and] at hg
    obtain ⟨⟨h0, hadj⟩, hT⟩ := hg
    simp only [T, Prod.mk.injEq] at hT
    have hE : ∀ r, E g r = k + 1 := by
      intro r
      fin_cases r
      · exact hT.1
      · exact hT.2.1
      · exact hT.2.2
    obtain ⟨hc, _⟩ := closed (K := k + 1) (by ring) g hadj hE
    have : Fin.init g 0 = g (Fin.last _) := by
      show g (Fin.castSucc 0) = _
      rw [Fin.castSucc_zero, hc]
    show Fin.snoc (Fin.init g) (Fin.init g 0) = g
    rw [this]
    exact Fin.snoc_init_self g

end H129209

theorem OMA.solution : type_of% @OMA.S_mo_129209.main := by
  intro k hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [show 3 * (k + 1) = 3 * k + 3 by ring, Nat.add_sub_cancel, ← H129209.walks_eq_balls,
    OMA.S_mo_129209.dp, H129209.hanoi_eq, H129209.HW_zero]

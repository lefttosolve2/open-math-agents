import OMAStatements.S_mo_104833
import Mathlib

open OMA.S_mo_104833

namespace OMA.P_mo_104833

variable {n m l : Nat} {G : SimpleGraph n} {H : SimpleGraph m} {J : SimpleGraph l}

lemma induced_trans (a : HasInduced G H) (b : HasInduced H J) : HasInduced G J := by
  obtain ⟨f, hf, ha⟩ := a
  obtain ⟨g, hg, hb⟩ := b
  exact ⟨f ∘ g, fun i j e => hg _ _ (hf _ _ e), fun i j => (ha _ _).trans (hb _ _)⟩

lemma induced_refl (G : SimpleGraph n) : HasInduced G G :=
  ⟨id, fun _ _ e => e, fun _ _ => Iff.rfl⟩

lemma size_bound (h : HasInduced G H) : m ≤ n := by
  obtain ⟨f, hf, _⟩ := h
  simpa using Fintype.card_le_of_injective f (fun _ _ => hf _ _)

instance (k : Nat) (i j : Fin k) : Decidable ((pathGraph k).adj i j) := by
  change Decidable (_ + 1 = _ ∨ _ + 1 = _)
  infer_instance

instance (k : Nat) (i j : Fin k) : Decidable ((cycleGraph k).adj i j) := by
  unfold cycleGraph
  infer_instance

instance (k : Nat) (i j : Fin k) : Decidable ((antiholeGraph k).adj i j) := by
  unfold antiholeGraph complGraph
  infer_instance

instance [∀ i j, Decidable (G.adj i j)] [∀ i j, Decidable (H.adj i j)] :
    Decidable (HasInduced G H) := by
  unfold HasInduced
  infer_instance

def search (G : SimpleGraph n) (H : SimpleGraph m)
    [∀ i j, Decidable (G.adj i j)] [∀ i j, Decidable (H.adj i j)] :
    (d : Nat) → d ≤ m → (Fin m → Fin n) → Bool
  | 0, _, _ => true
  | d + 1, hd, f =>
    let i : Fin m := ⟨d, hd⟩
    (List.finRange n).any fun v =>
      ((List.finRange m).all fun j =>
        if d < j.val then decide (v ≠ f j ∧ (G.adj v (f j) ↔ H.adj i j)) else true) &&
      search G H d (Nat.le_of_succ_le hd) (fun j => if j = i then v else f j)

lemma search_true [∀ i j, Decidable (G.adj i j)] [∀ i j, Decidable (H.adj i j)]
    (d : Nat) (hd : d ≤ m) (f : Fin m → Fin n)
    (g : Fin m → Fin n) (hg : ∀ i j, g i = g j → i = j)
    (ag : ∀ i j, G.adj (g i) (g j) ↔ H.adj i j)
    (a : ∀ j, d ≤ j.val → f j = g j) : search G H d hd f = true := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    let i : Fin m := ⟨d, hd⟩
    simp only [search, List.any_eq_true, Bool.and_eq_true, List.all_eq_true]
    refine ⟨g i, List.mem_finRange _, ?_, ?_⟩
    · intro j _
      by_cases hj : d < j.val
      · rw [if_pos hj, a j hj, decide_eq_true_eq]
        exact ⟨fun eq => (Nat.ne_of_lt hj) (congrArg Fin.val (hg _ _ eq)), ag i j⟩
      · exact if_neg hj
    · apply ih
      intro j hj
      split
      next eq => exact congrArg g eq.symm
      next ne =>
        apply a
        have hv : j.val ≠ d := fun ev => ne (Fin.ext ev)
        omega

lemma search_false [∀ i j, Decidable (G.adj i j)] [∀ i j, Decidable (H.adj i j)]
    (f : Fin m → Fin n) (h : search G H m le_rfl f = false) : ¬ HasInduced G H := by
  rintro ⟨g, hg, a⟩
  have ht := search_true (G := G) (H := H) m le_rfl f g hg a
    (fun j hj => by have := j.isLt; omega)
  simp [h] at ht

lemma anti_five : HasInduced (antiholeGraph 5) (cycleGraph 5) := by
  refine ⟨fun i => i + i, ?_, ?_⟩ <;> decide

lemma path_cycle {k : Nat} (hk : 7 ≤ k) : HasInduced (cycleGraph k) (pathGraph 6) := by
  refine ⟨fun i => ⟨i.val, by omega⟩, fun i j e => Fin.ext (congrArg (fun x => x.val) e), ?_⟩
  intro i j
  simp only [cycleGraph, pathGraph]
  omega

def Good (G : SimpleGraph n) : Prop :=
  ¬ HasInduced G (pathGraph 6) ∧ ¬ HasInduced G (cycleGraph 5) ∧
    ∀ k, 6 ≤ k → ¬ HasInduced G (antiholeGraph k)

lemma characterization : IsMO104833 G ↔ Good G := by
  constructor
  · rintro ⟨b, a, e, p⟩
    refine ⟨p, (b 5 (by decide) (by decide)).1, fun k hk => ?_⟩
    by_cases h : k = 6
    · subst k; exact a
    by_cases ho : k % 2 = 1
    · exact (b k (by omega) ho).2
    exact (e k (by omega) (by omega)).2
  · rintro ⟨p, c, a⟩
    refine ⟨fun k hk ho => ⟨?_, ?_⟩, a 6 (by decide), fun k hk _ => ⟨?_, a k (by omega)⟩, p⟩
    · by_cases h : k = 5
      · subst k; exact c
      exact fun hc => p (induced_trans hc (path_cycle (by omega)))
    · by_cases h : k = 5
      · subst k
        exact fun hc => c (induced_trans hc anti_five)
      exact a k (by omega)
    · exact fun hc => p (induced_trans hc (path_cycle (by omega)))

lemma good_induced (g : Good G) (h : HasInduced G H) : Good H :=
  ⟨fun p => g.1 (induced_trans h p), fun c => g.2.1 (induced_trans h c),
    fun k hk a => g.2.2 k hk (induced_trans h a)⟩

def Excluded (G : SimpleGraph n) : Prop :=
  ∀ (k : Nat) (J : SimpleGraph k),
    (k = 6 ∧ HEq J (pathGraph 6)) ∨ (k = 5 ∧ HEq J (cycleGraph 5)) ∨
      (6 ≤ k ∧ J = antiholeGraph k) → ¬ HasInduced G J

lemma good_iff : Good G ↔ Excluded G := by
  constructor
  · rintro ⟨p, c, a⟩ k J (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hk, rfl⟩)
    · exact (eq_of_heq h).symm ▸ p
    · exact (eq_of_heq h).symm ▸ c
    · exact a k hk
  · intro f
    exact ⟨f _ _ (Or.inl ⟨rfl, HEq.rfl⟩), f _ _ (Or.inr (Or.inl ⟨rfl, HEq.rfl⟩)),
      fun _ hk => f _ _ (Or.inr (Or.inr ⟨hk, rfl⟩))⟩

def Connected (J : SimpleGraph l) : Prop :=
  ∀ p : Fin l → Prop, (∀ i j, J.adj i j → (p i ↔ p j)) → ∀ i j, p i ↔ p j

def NoUniversal (J : SimpleGraph l) : Prop := ∀ i, ∃ j, i ≠ j ∧ ¬ J.adj i j

lemma connected_steps (step : ∀ i j : Fin l, i.val + 1 = j.val →
    J.adj i j ∨ ∃ t, J.adj i t ∧ J.adj j t) : Connected J := by
  intro p a i j
  have hk : 0 < l := Nat.zero_lt_of_lt i.isLt
  have base (v : Nat) (hv : v < l) : p ⟨v, hv⟩ ↔ p ⟨0, hk⟩ := by
    induction v with
    | zero => rfl
    | succ v ih =>
      have hv' : v < l := by omega
      apply Iff.trans _ (ih hv')
      rcases step ⟨v, hv'⟩ ⟨v + 1, hv⟩ rfl with e | ⟨t, e, e'⟩
      · exact (a _ _ e).symm
      · exact (a _ _ e').trans (a _ _ e).symm
  exact (base i.val i.isLt).trans (base j.val j.isLt).symm

lemma obstruction_properties (k : Nat) (J : SimpleGraph k)
    (h : (k = 6 ∧ HEq J (pathGraph 6)) ∨ (k = 5 ∧ HEq J (cycleGraph 5)) ∨
      (6 ≤ k ∧ J = antiholeGraph k)) : Connected J ∧ NoUniversal J := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hk, rfl⟩
  · cases h
    exact ⟨connected_steps (fun _ _ e => Or.inl (Or.inl e)), by unfold NoUniversal; decide⟩
  · cases h
    exact ⟨connected_steps (fun _ _ e => Or.inl ⟨by decide, Or.inl e⟩), by unfold NoUniversal; decide⟩
  · constructor
    · apply connected_steps
      intro i j e
      by_cases h : i.val + 3 < k
      · refine Or.inr ⟨⟨i.val + 3, h⟩, ?_, ?_⟩ <;>
          simp only [antiholeGraph, complGraph, cycleGraph, ne_eq, Fin.ext_iff] <;> omega
      · refine Or.inr ⟨⟨i.val - 2, by omega⟩, ?_, ?_⟩ <;>
          simp only [antiholeGraph, complGraph, cycleGraph, ne_eq, Fin.ext_iff] <;> omega
    · intro i
      by_cases h : i.val + 1 < k
      · refine ⟨⟨i.val + 1, h⟩, ?_, ?_⟩
        · simp only [ne_eq, Fin.ext_iff]; omega
        · exact fun e => e.2 ⟨by omega, Or.inl rfl⟩
      · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
        · simp only [ne_eq, Fin.ext_iff]; omega
        · exact fun e => e.2 ⟨by omega, Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩

lemma union_induced (hc : Connected J) (h : HasInduced (disjointUnion G H) J) :
    HasInduced G J ∨ HasInduced H J := by
  classical
  obtain ⟨f, hf, a⟩ := h
  have side : ∀ i j, (f i).val < n ↔ (f j).val < n := hc _ (by
    intro i j e
    rcases (a _ _).2 e with ⟨hi, hj, _⟩ | ⟨hi, hj, _⟩ <;> omega)
  by_cases hleft : ∀ i, (f i).val < n
  · refine Or.inl ⟨fun i => ⟨(f i).val, hleft i⟩, ?_, ?_⟩
    · intro i j e; exact hf _ _ (Fin.ext (congrArg (fun x => x.val) e))
    · intro i j
      rw [← a]
      constructor
      · exact fun e => Or.inl ⟨hleft i, hleft j, e⟩
      · rintro (⟨_, _, e⟩ | ⟨hi, _, _⟩)
        · exact e
        · have := hleft i; omega
  · push Not at hleft
    obtain ⟨i, hi⟩ := hleft
    have hr (j) : n ≤ (f j).val := by
      have s := side i j
      omega
    refine Or.inr ⟨fun i => ⟨(f i).val - n, by have := (f i).isLt; omega⟩, ?_, ?_⟩
    · intro i j e
      have ev := congrArg Fin.val e
      exact hf _ _ (Fin.ext (by have := hr i; have := hr j; dsimp at ev; omega))
    · intro i j
      rw [← a]
      constructor
      · exact fun e => Or.inr ⟨hr i, hr j, e⟩
      · rintro (⟨hi, _, _⟩ | ⟨_, _, e⟩)
        · have := hr i; omega
        · exact e

lemma apex_induced (hu : NoUniversal J) (h : HasInduced (addUniversal G) J) :
    HasInduced G J := by
  obtain ⟨f, hf, a⟩ := h
  have low (i) : (f i).val < n := by
    by_contra! hi
    have hi' : (f i).val = n := by have := (f i).isLt; omega
    obtain ⟨j, hij, hn⟩ := hu i
    have hj : (f j).val < n := by
      have := (f j).isLt
      have hn' : (f i).val ≠ (f j).val := fun e => hij (hf _ _ (Fin.ext e))
      omega
    exact hn ((a _ _).1 (Or.inr (Or.inl ⟨hi', hj⟩)))
  refine ⟨fun i => ⟨(f i).val, low i⟩, fun i j e => hf _ _ (Fin.ext (congrArg (fun x => x.val) e)), ?_⟩
  intro i j
  rw [← a]
  constructor
  · exact fun e => Or.inl ⟨low i, low j, e⟩
  · rintro (⟨_, _, e⟩ | ⟨hi, _⟩ | ⟨hj, _⟩)
    · exact e
    · have := low i; omega
    · have := low j; omega

lemma p4_path : HasInduced (pathGraph 6) (pathGraph 4) :=
  ⟨fun i => ⟨i.val, by omega⟩, fun i j e => Fin.ext (congrArg (fun x => x.val) e), fun _ _ => Iff.rfl⟩

lemma p4_five : HasInduced (cycleGraph 5) (pathGraph 4) := by
  refine ⟨fun i => ⟨i.val, by omega⟩, fun i j e => Fin.ext (congrArg (fun x => x.val) e), ?_⟩
  intro i j
  simp only [cycleGraph, pathGraph]
  omega

lemma p4_anti {k : Nat} (hk : 6 ≤ k) : HasInduced (antiholeGraph k) (pathGraph 4) := by
  let f (i : Fin 4) : Fin k := ⟨if i.val = 0 then 2 else if i.val = 1 then 0 else
    if i.val = 2 then 3 else 1, by split_ifs <;> omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro i j e
    have h := congrArg Fin.val e
    simp only [f] at h
    apply Fin.ext
    split_ifs at h <;> omega
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [antiholeGraph, complGraph, cycleGraph, pathGraph, ne_eq, Fin.ext_iff, f] <;>
      norm_num <;> omega

lemma c4_anti {k : Nat} (hk : 6 ≤ k) : HasInduced (antiholeGraph k) (cycleGraph 4) := by
  let f (i : Fin 4) : Fin k := ⟨if i.val = 0 then 0 else if i.val = 1 then 3 else
    if i.val = 2 then 1 else 4, by split_ifs <;> omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro i j e
    have h := congrArg Fin.val e
    simp only [f] at h
    apply Fin.ext
    split_ifs at h <;> omega
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [antiholeGraph, complGraph, cycleGraph, ne_eq, Fin.ext_iff, f] <;>
      norm_num <;> omega

lemma p4_free (h : ¬ HasInduced G (pathGraph 4)) : Good G :=
  ⟨fun e => h (induced_trans e p4_path), fun e => h (induced_trans e p4_five),
    fun _ hk e => h (induced_trans e (p4_anti hk))⟩

lemma friendship_p4 (m : Nat) : ¬ HasInduced (friendshipGraph m) (pathGraph 4) := by
  rintro ⟨f, hf, a⟩
  have low (i : Fin 4) : (f i).val < 2 * m := by
    by_contra! hi
    have hi' : (f i).val = 2 * m := by have := (f i).isLt; omega
    have hu : NoUniversal (pathGraph 4) := by unfold NoUniversal; decide
    obtain ⟨j, hij, hn⟩ := hu i
    have hj : (f j).val < 2 * m := by
      have := (f j).isLt
      have hn' : (f i).val ≠ (f j).val := fun e => hij (hf _ _ (Fin.ext e))
      omega
    exact hn ((a _ _).1 (Or.inl ⟨hi', hj⟩))
  have e₁ := (a 1 0).2 (by decide)
  have e₂ := (a 1 2).2 (by decide)
  have h₀ := low 0
  have h₁ := low 1
  have h₂ := low 2
  simp only [friendshipGraph] at e₁ e₂
  have e : (f 0).val = (f 2).val := by omega
  exact (by decide : (0 : Fin 4) ≠ 2) (hf _ _ (Fin.ext e))

lemma split_induced (s : IsSplit G) (h : HasInduced G H) : IsSplit H := by
  obtain ⟨p, hp, hn⟩ := s
  obtain ⟨f, hf, a⟩ := h
  exact ⟨p ∘ f, fun i j e pi pj => (a _ _).1 (hp _ _ (fun z => e (hf _ _ z)) pi pj),
    fun i j pi pj e => hn _ _ pi pj ((a _ _).2 e)⟩

lemma split_test [∀ i j, Decidable (G.adj i j)] (s : IsSplit G) :
    ∃ p : Fin n → Bool, (∀ i j, i ≠ j → p i = true → p j = true → G.adj i j) ∧
      (∀ i j, p i = false → p j = false → ¬ G.adj i j) := by
  classical
  obtain ⟨p, hp, hn⟩ := s
  exact ⟨fun i => decide (p i), by simpa only [decide_eq_true_eq] using hp,
    by simpa only [decide_eq_false_iff_not] using hn⟩

lemma split_good (s : IsSplit G) : Good G := by
  refine ⟨fun h => ?_, fun h => ?_, fun k hk h => ?_⟩
  · exact (by decide : ¬ _) (split_test (split_induced s h))
  · exact (by decide : ¬ _) (split_test (split_induced s h))
  · exact (by decide : ¬ _) (split_test (split_induced s (induced_trans h (c4_anti hk))))

lemma small_berge {n : Nat} (h : n ≤ 8) {G : SimpleGraph n}
    (h5 : n ≥ 5 → ¬ HasInduced G (cycleGraph 5) ∧ ¬ HasInduced G (antiholeGraph 5))
    (h7 : n ≥ 7 → ¬ HasInduced G (cycleGraph 7) ∧ ¬ HasInduced G (antiholeGraph 7)) :
    IsBerge G := by
  intro k hk ho
  by_cases hn : k ≤ n
  · have e : k = 5 ∨ k = 7 := by omega
    rcases e with rfl | rfl
    · exact h5 hn
    · exact h7 hn
  exact ⟨fun e => hn (size_bound e), fun e => hn (size_bound e)⟩

end OMA.P_mo_104833

open OMA.P_mo_104833

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_mo_104833.main := by
  refine ⟨fun {_} _ => characterization, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact fun {_ _} G H g h => characterization.mpr (good_induced (characterization.mp g) h)
  · intro n m G H g h
    apply characterization.mpr
    apply good_iff.mpr
    intro k J ob e
    rcases union_induced (obstruction_properties k J ob).1 e with e | e
    · exact good_iff.mp (characterization.mp g) k J ob e
    · exact good_iff.mp (characterization.mp h) k J ob e
  · intro n G g
    apply characterization.mpr
    apply good_iff.mpr
    intro k J ob e
    exact good_iff.mp (characterization.mp g) k J ob (apex_induced (obstruction_properties k J ob).2 e)
  · exact fun m => characterization.mpr (p4_free (friendship_p4 m))
  · exact fun {_} _ h => characterization.mpr (p4_free h)
  · exact fun {_} _ h => characterization.mpr (split_good h)
  · apply characterization.mpr
    exact ⟨fun e => by have := size_bound e; omega, fun e => by have := size_bound e; omega,
      fun k hk e => by have := size_bound e; omega⟩
  · apply characterization.mpr
    refine ⟨search_false (fun _ => 0) (by decide +kernel), search_false (fun _ => 0) (by decide +kernel), fun k hk e => ?_⟩
    have h : k = 6 := by have := size_bound e; omega
    subst k
    exact (search_false (fun _ => 0) (by decide +kernel) : ¬ HasInduced (cycleGraph 6) (antiholeGraph 6)) e
  · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · exact small_berge (by decide) (fun _ => ⟨search_false (fun _ => 0) (by decide +kernel), search_false (fun _ => 0) (by decide +kernel)⟩) (by omega)
    · intro k hk e
      have h : k = 5 ∨ k = 6 := by have := size_bound e; omega
      rcases h with rfl | rfl
      · exact (search_false (fun _ => 0) (by decide +kernel) : ¬ HasInduced (pathGraph 6) (antiholeGraph 5)) e
      · exact (search_false (fun _ => 0) (by decide +kernel) : ¬ HasInduced (pathGraph 6) (antiholeGraph 6)) e
    · exact fun h => h.2.2.2 (induced_refl _)
    · exact fun e => by have := size_bound e; omega
    · exact fun k hk e => by have := size_bound e; omega
    · exact fun h => (characterization.mp h).2.1 (induced_refl _)
    · exact small_berge (by decide) (fun _ => ⟨search_false (fun _ => 0) (by decide +kernel), search_false (fun _ => 0) (by decide +kernel)⟩) (by omega)
    · exact search_false (fun _ => 0) (by decide +kernel)
    · exact fun h => h.2.1 (induced_refl _)
    · exact small_berge (by decide) (fun _ => ⟨search_false (fun _ => 0) (by decide +kernel), search_false (fun _ => 0) (by decide +kernel)⟩)
        (fun _ => ⟨search_false (fun _ => 0) (by decide +kernel), search_false (fun _ => 0) (by decide +kernel)⟩)
    · exact search_false (fun _ => 0) (by decide +kernel)
    · exact search_false (fun _ => 0) (by decide +kernel)
    · exact fun h => (characterization.mp h).2.2 8 (by decide) (induced_refl _)

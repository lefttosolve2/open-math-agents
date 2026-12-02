import OMAStatements.S_arxiv_1810_08963
import Mathlib

open OMA.S_arxiv_1810_08963 in
def OMA.Arch' (B : Finset ℕ) : Prop :=
  B ⊆ S ∧ (∀ a ∈ B, ∀ b ∈ B, op a b ∈ B) ∧ (∀ a ∈ B, ∀ b ∈ B, b ≤ times 3 a)

instance OMA.Arch'_dec (B : Finset ℕ) : Decidable (OMA.Arch' B) := by
  unfold OMA.Arch'; infer_instance

open OMA.S_arxiv_1810_08963 in
theorem OMA.op_le7 (a b : ℕ) : op a b ≤ 7 := by
  unfold op
  apply Finset.sup_le
  intro c hc
  have : c ∈ S := (Finset.mem_filter.mp hc).1
  exact (show ∀ c ∈ S, id c ≤ 7 by decide) c this

open OMA.S_arxiv_1810_08963 in
theorem OMA.times_one : ∀ n, 1 ≤ n → times n 1 = 1
  | 0, h => absurd h (by norm_num)
  | 1, _ => rfl
  | (n + 2), _ => by
      show op (times (n + 1) 1) 1 = 1
      rw [OMA.times_one (n + 1) (by omega)]; decide

open OMA.S_arxiv_1810_08963 in
theorem OMA.arch_iff (B : Finset ℕ) : IsArchSubsemigroup B ↔ OMA.Arch' B := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    intro a ha b hb
    obtain ⟨n, hn, hle⟩ := h3 a ha b hb
    have haS := h1 ha
    have hbS := h1 hb
    by_cases ha1 : a = 1
    · subst ha1
      rw [OMA.times_one n hn] at hle
      rw [OMA.times_one 3 (by norm_num)]; exact hle
    · have key : ∀ x ∈ S, x ≠ 1 → times 3 x = 7 := by decide
      have hb7 : ∀ y ∈ S, y ≤ 7 := by decide
      rw [key a haS ha1]; exact hb7 b hbS
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun a ha b hb => ⟨3, by norm_num, h3 a ha b hb⟩⟩

open OMA.S_arxiv_1810_08963 in
theorem OMA.part3 (B : Finset ℕ) : IsBlock B ↔ (B = {1} ∨ B = {3, 4, 6, 7}) := by
  have fin : ∀ B ∈ S.powerset, ((OMA.Arch' B ∧ ∀ B' ∈ S.powerset, OMA.Arch' B' → B ⊆ B' → B' = B)
      ↔ (B = {1} ∨ B = {3, 4, 6, 7})) := by decide +kernel
  have hblk : IsBlock B ↔ (OMA.Arch' B ∧ ∀ B' ∈ S.powerset, OMA.Arch' B' → B ⊆ B' → B' = B) := by
    unfold IsBlock
    simp only [OMA.arch_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun B' _ hB' hs => h2 B' hB' hs⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun B' hB' hs => h2 B' (Finset.mem_powerset.mpr hB'.1) hB' hs⟩
  by_cases hS : B ⊆ S
  · rw [hblk]; exact fin B (Finset.mem_powerset.mpr hS)
  · constructor
    · intro h; exact absurd ((OMA.arch_iff B).mp h.1).1 hS
    · rintro (h | h) <;> subst h <;> exact absurd (by decide) hS

open OMA.S_arxiv_1810_08963 in
theorem OMA.sim_symm {A : Type} {d : A → A → ℕ} (hd : IsSMetric d) {u v : A}
    (h : sim1 d u v) : sim1 d v u := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [hd.2.1]; exact h)

open OMA.S_arxiv_1810_08963 in
theorem OMA.sim_trans {A : Type} {d : A → A → ℕ} (hd : IsSMetric d) {u v w : A}
    (h1 : sim1 d u v) (h2 : sim1 d v w) : sim1 d u w := by
  obtain ⟨hS, hsym, htri⟩ := hd
  by_cases huv : u = v
  · subst huv; exact h2
  by_cases hvw : v = w
  · subst hvw; exact h1
  by_cases huw : u = w
  · exact Or.inl huw
  right
  have a1 : d u v ≤ 1 := h1.resolve_left huv
  have a2 : d v w ≤ 1 := h2.resolve_left hvw
  have pos : ∀ x ∈ S, 1 ≤ x := by decide
  have e1 : d u v = 1 := le_antisymm a1 (pos _ (hS _ _ huv))
  have e2 : d v w = 1 := le_antisymm a2 (pos _ (hS _ _ hvw))
  have := htri u v w huv hvw huw
  rw [e1, e2] at this
  exact this.trans (by decide)

open OMA.S_arxiv_1810_08963 in
theorem OMA.lemL {A : Type} {d : A → A → ℕ} (hd : IsSMetric d) {u' u v : A}
    (h1 : sim1 d u' u) (h2 : ¬ sim1 d u v) :
    ((d u' v = 3 ∨ d u' v = 4) ↔ (d u v = 3 ∨ d u v = 4)) := by
  by_cases he : u' = u
  · subst he; exact Iff.rfl
  have hS := hd.1
  have hsym := hd.2.1
  have htri := hd.2.2
  have pos : ∀ x ∈ S, 1 ≤ x := by decide
  have e1 : d u' u = 1 := le_antisymm (h1.resolve_left he) (pos _ (hS _ _ he))
  have e1' : d u u' = 1 := by rw [hsym]; exact e1
  have huv : u ≠ v := fun h => h2 (Or.inl h)
  have hu'v : u' ≠ v := by
    intro h; subst h; exact h2 (OMA.sim_symm hd h1)
  have x1 : d u v ≠ 1 := fun h => h2 (Or.inr (le_of_eq h))
  have x2 : d u' v ≠ 1 := by
    intro h
    apply h2; right
    have := htri u u' v (Ne.symm he) hu'v huv
    rw [e1', h] at this
    exact this.trans (by decide)
  have t1 := htri u' u v he huv hu'v
  have t2 := htri u u' v (Ne.symm he) hu'v huv
  rw [e1] at t1
  rw [e1'] at t2
  have fin : ∀ x ∈ S, ∀ y ∈ S, x ≠ 1 → y ≠ 1 → x ≤ op 1 y → y ≤ op 1 x →
      ((x = 3 ∨ x = 4) ↔ (y = 3 ∨ y = 4)) := by decide
  exact fin _ (hS _ _ hu'v) _ (hS _ _ huv) x2 x1 t1 t2

open OMA.S_arxiv_1810_08963 in
theorem OMA.part4 (A : Type) (d : A → A → ℕ) (hd : IsSMetric d) (u0 v0 : A)
    (hb : ball d u0 ≠ ball d v0) :
    (∀ u ∈ ball d u0, ∀ v ∈ ball d v0, d u v = 3 ∨ d u v = 4) ∨
    (∀ u ∈ ball d u0, ∀ v ∈ ball d v0, d u v = 6 ∨ d u v = 7) := by
  have hn : ¬ sim1 d u0 v0 := by
    intro h; apply hb; ext w
    show sim1 d u0 w ↔ sim1 d v0 w
    exact ⟨fun h' => OMA.sim_trans hd (OMA.sim_symm hd h) h', fun h' => OMA.sim_trans hd h h'⟩
  have hS := hd.1
  have hsym := hd.2.1
  have split : ∀ x ∈ S, x ≠ 1 → ¬ (x = 3 ∨ x = 4) → (x = 6 ∨ x = 7) := by decide
  -- for u ~ u0 and v ~ v0, the class of d u v equals that of d u0 v0
  have key : ∀ u ∈ ball d u0, ∀ v ∈ ball d v0,
      (¬ sim1 d u v) ∧ ((d u v = 3 ∨ d u v = 4) ↔ (d u0 v0 = 3 ∨ d u0 v0 = 4)) := by
    intro u hu v hv
    have hu' : sim1 d u0 u := hu
    have hv' : sim1 d v0 v := hv
    have nuv : ¬ sim1 d u v := fun h =>
      hn (OMA.sim_trans hd hu' (OMA.sim_trans hd h (OMA.sim_symm hd hv')))
    have nu0v : ¬ sim1 d u0 v := fun h => hn (OMA.sim_trans hd h (OMA.sim_symm hd hv'))
    have nv0u0 : ¬ sim1 d v0 u0 := fun h => hn (OMA.sim_symm hd h)
    refine ⟨nuv, ?_⟩
    rw [OMA.lemL hd (OMA.sim_symm hd hu') nu0v, hsym u0 v, hsym u0 v0]
    exact OMA.lemL hd (OMA.sim_symm hd hv') nv0u0
  by_cases hc : d u0 v0 = 3 ∨ d u0 v0 = 4
  · left; intro u hu v hv; exact (key u hu v hv).2.mpr hc
  · right; intro u hu v hv
    obtain ⟨nuv, hiff⟩ := key u hu v hv
    have huv : u ≠ v := fun h => nuv (Or.inl h)
    have x1 : d u v ≠ 1 := fun h => nuv (Or.inr (le_of_eq h))
    exact split _ (hS _ _ huv) x1 (fun h => hc (hiff.mp h))

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_08963.main := by
  refine ⟨by decide +kernel, by decide +kernel, OMA.part3, OMA.part4⟩

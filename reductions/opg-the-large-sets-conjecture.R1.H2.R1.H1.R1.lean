import OMAReductions.R_opg_the_large_sets_conjecture_R1_H2_R1

/-! A uniform finite window for binary progressions rules out any ternary counterexample
with an arbitrarily long gap in one color. On the remaining bounded-gap colorings, split
off the pair problem. Compactness turns that pair result into a finite test that can be used
in the longer-progression problem. -/

namespace OMA.R_opg_the_large_sets_conjecture_R1_H2_R1_H1_R1

open OMA.S_opg_the_large_sets_conjecture

/-- For a fixed progression length, a finite initial interval works for all colorings. -/
private theorem finite_window {r m : ℕ} {L : Set ℕ}
    (h : ∀ f : ℕ → Fin r, ∃ a d : ℕ, 0 < a ∧ d ∈ L ∧
      ∀ i < m, f (a + i * d) = f a) :
    ∃ N : ℕ, ∀ f : ℕ → Fin r, ∃ a d : ℕ, 0 < a ∧ d ∈ L ∧
      a + m * d < N ∧ ∀ i < m, f (a + i * d) = f a := by
  classical
  let _ : TopologicalSpace (Fin r) := ⊥
  let _ : DiscreteTopology (Fin r) := ⟨rfl⟩
  let P := {p : ℕ × ℕ // 0 < p.1 ∧ p.2 ∈ L}
  let U (p : P) : Set (ℕ → Fin r) :=
    ⋂ i : Fin m, {f | f (p.val.1 + i.val * p.val.2) = f p.val.1}
  have hopen (p : P) : IsOpen (U p) := by
    apply isOpen_iInter_of_finite
    intro i
    let F : (ℕ → Fin r) → Fin r × Fin r := fun f =>
      (f (p.val.1 + i.val * p.val.2), f p.val.1)
    have hF : Continuous F := (continuous_apply _).prodMk (continuous_apply _)
    exact (isOpen_discrete {c : Fin r × Fin r | c.1 = c.2}).preimage hF
  have hcover : Set.univ ⊆ ⋃ p, U p := by
    intro f _
    obtain ⟨a, d, ha, hd, hm⟩ := h f
    exact Set.mem_iUnion.mpr ⟨⟨(a, d), ha, hd⟩, Set.mem_iInter.mpr fun i => hm i i.isLt⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  refine ⟨s.sup (fun p => p.val.1 + m * p.val.2) + 1, ?_⟩
  intro f
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ f))
  obtain ⟨hps, hf⟩ := Set.mem_iUnion.mp hp
  have hbound := Finset.le_sup (f := fun q => q.val.1 + m * q.val.2) hps
  exact ⟨p.val.1, p.val.2, p.property.1, p.property.2,
    Nat.lt_succ_of_le hbound, fun i hi => Set.mem_iInter.mp hf ⟨i, hi⟩⟩

private theorem omitted_color_window {L : Set ℕ} (hL : IsLarge L 2)
    (f : ℕ → Fin 3) (m : ℕ)
    (hgaps : ∃ c : Fin 3, ∀ B : ℕ, ∃ b : ℕ, ∀ i < B, f (b + i) ≠ c) :
    ∃ a d : ℕ, 0 < a ∧ d ∈ L ∧ ∀ i < m, f (a + i * d) = f a := by
  classical
  obtain ⟨N, hN⟩ := finite_window (fun g => hL g m)
  obtain ⟨c, hc⟩ := hgaps
  obtain ⟨b, hb⟩ := hc N
  let decode : Fin 2 → Fin 3 := c.succAbove
  let encode : Fin 3 → Fin 2 := Function.invFun decode
  have hdecode {x : Fin 3} (hx : x ≠ c) : decode (encode x) = x := by
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
    exact congrArg decode (Function.leftInverse_invFun (f := decode)
      Fin.succAbove_right_injective i)
  obtain ⟨a, d, ha, hd, hbound, hmono⟩ := hN (fun i => encode (f (b + i)))
  refine ⟨b + a, d, by omega, hd, ?_⟩
  intro i hi
  have hpos : a + i * d < N :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right d hi.le) a).trans_lt hbound
  have hbase : a < N := by omega
  have he := congrArg decode (hmono i hi)
  change decode (encode (f (b + (a + i * d)))) = decode (encode (f (b + a))) at he
  rw [hdecode (hb _ hpos), hdecode (hb _ hbase), ← Nat.add_assoc] at he
  exact he

/-- The distance graph of a 2-large set has a monochromatic edge in every ternary
coloring in which each color occurs with bounded gaps. -/
def H1 : Prop :=
  ∀ L : Set ℕ, (∀ d ∈ L, 0 < d) → (¬ ∃ d₀ > 0, ∀ k > 0, k * d₀ ∈ L) →
    IsLarge L 2 → ∀ f : ℕ → Fin 3,
    (∀ c : Fin 3, ∃ B : ℕ, ∀ b : ℕ, ∃ i < B, f (b + i) = c) →
    ∃ a d : ℕ, 0 < a ∧ d ∈ L ∧ f (a + d) = f a

/-- Given a uniform finite certificate for the pair property, find length-three and
longer progressions in ternary colorings with bounded gaps for all colors. -/
def H2 : Prop :=
  ∀ L : Set ℕ, (∀ d ∈ L, 0 < d) → (¬ ∃ d₀ > 0, ∀ k > 0, k * d₀ ∈ L) →
    IsLarge L 2 →
    (∃ N : ℕ, ∀ g : ℕ → Fin 3, ∃ a d : ℕ, 0 < a ∧ d ∈ L ∧ a + d < N ∧
      g (a + d) = g a) →
    ∀ (f : ℕ → Fin 3) (m : ℕ), 3 ≤ m →
    (∀ c : Fin 3, ∃ B : ℕ, ∀ b : ℕ, ∃ i < B, f (b + i) = c) →
    ∃ a d : ℕ, 0 < a ∧ d ∈ L ∧ ∀ i < m, f (a + i * d) = f a

theorem main : H1 → H2 → OMA.R_opg_the_large_sets_conjecture_R1_H2_R1.H1 := by
  classical
  intro h1 h2 L hpos hnot _ _ hL
  have missing (f : ℕ → Fin 3)
      (h : ¬ ∀ c : Fin 3, ∃ B : ℕ, ∀ b : ℕ, ∃ i < B, f (b + i) = c) :
      ∃ c : Fin 3, ∀ B : ℕ, ∃ b : ℕ, ∀ i < B, f (b + i) ≠ c := by
    push_neg at h
    exact h
  have hpairs (f : ℕ → Fin 3) : ∃ a d : ℕ, 0 < a ∧ d ∈ L ∧
      ∀ i < 2, f (a + i * d) = f a := by
    by_cases h : ∀ c : Fin 3, ∃ B : ℕ, ∀ b : ℕ, ∃ i < B, f (b + i) = c
    · obtain ⟨a, d, ha, hd, he⟩ := h1 L hpos hnot hL f h
      refine ⟨a, d, ha, hd, fun i hi => ?_⟩
      have hor : i = 0 ∨ i = 1 := by omega
      rcases hor with rfl | rfl <;> simp [he]
    · exact omitted_color_window hL f 2 (missing f h)
  intro f m
  by_cases hm : m ≤ 2
  · obtain ⟨a, d, ha, hd, hmono⟩ := hpairs f
    exact ⟨a, d, ha, hd, fun i hi => hmono i (hi.trans_le hm)⟩
  by_cases h : ∀ c : Fin 3, ∃ B : ℕ, ∀ b : ℕ, ∃ i < B, f (b + i) = c
  · obtain ⟨N, hN⟩ := finite_window hpairs
    have hcertificate : ∃ N : ℕ, ∀ g : ℕ → Fin 3, ∃ a d : ℕ, 0 < a ∧ d ∈ L ∧
        a + d < N ∧ g (a + d) = g a := by
      refine ⟨N, fun g => ?_⟩
      obtain ⟨a, d, ha, hd, hbound, hmono⟩ := hN g
      exact ⟨a, d, ha, hd, by omega, by simpa using hmono 1 (by decide)⟩
    exact h2 L hpos hnot hL hcertificate f m (by omega) h
  · exact omitted_color_window hL f m (missing f h)

end OMA.R_opg_the_large_sets_conjecture_R1_H2_R1_H1_R1


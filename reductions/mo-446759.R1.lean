import OMAStatements.S_mo_446759

/-!
A repetition of isomorphism types in an automorphism tower persists after
applying the same number of further automorphism-group steps. Encoding
bounded finite groups by multiplication tables gives such a repetition.
Consequently unbounded stage orders characterize the target. To obtain
unbounded orders it suffices to find a tower with no adjacent repetition
and to rule out a repetition of period at least two in such a tower.
-/

namespace OMA.R_mo_446759_R1

open OMA.S_mo_446759

private theorem finiteStage (G : Type) [Group G] [Finite G] (n : ℕ) :
    Finite (tower G n).1 := by
  induction n with
  | zero => exact ‹Finite G›
  | succ n ih =>
    let _ := (tower G n).2
    let _ := ih
    change Finite (MulAut (tower G n).1)
    exact Finite.of_injective (fun f : MulAut (tower G n).1 => (f : (tower G n).1 → (tower G n).1))
      DFunLike.coe_injective

private theorem iso_add {G : Type} [Group G] {i j : ℕ} (h : TowerIso G i j) (k : ℕ) :
    TowerIso G (i + k) (j + k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    obtain ⟨e⟩ := ih
    let _ := (tower G (i + k)).2
    let _ := (tower G (j + k)).2
    exact ⟨MulAut.congr e⟩

private theorem iso_symm {G : Type} [Group G] {i j : ℕ} :
    TowerIso G i j → TowerIso G j i := by
  rintro ⟨e⟩
  let _ := (tower G i).2
  let _ := (tower G j).2
  exact ⟨e.symm⟩

private theorem iso_trans {G : Type} [Group G] {i j k : ℕ} :
    TowerIso G i j → TowerIso G j k → TowerIso G i k := by
  rintro ⟨e⟩ ⟨f⟩
  let _ := (tower G i).2
  let _ := (tower G j).2
  let _ := (tower G k).2
  exact ⟨e.trans f⟩

private noncomputable def toFin (A : Type) [Finite A] : A ≃ Fin (Nat.card A) := by
  let _ := Fintype.ofFinite A
  exact Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := A)).symm

private noncomputable def table (A : Type) [Group A] {m : ℕ} (e : A ≃ Fin m) :
    Fin m → Fin m → Fin m := fun x y => e (e.symm x * e.symm y)

private theorem table_iso {A B : Type} [Group A] [Group B] {m : ℕ}
    (e : A ≃ Fin m) (f : B ≃ Fin m) (h : table A e = table B f) : Nonempty (A ≃* B) := by
  refine ⟨{ e.trans f.symm with map_mul' := ?_ }⟩
  intro x y
  apply f.injective
  have eq := congrFun (congrFun h (e x)) (e y)
  simpa [table] using eq

private noncomputable def boundedCode (A : Type) [Group A] [Finite A] {b : ℕ}
    (h : Nat.card A ≤ b) : Σ n : Fin (b + 1), Fin n.val → Fin n.val → Fin n.val :=
  ⟨⟨Nat.card A, Nat.lt_succ_of_le h⟩, table A (toFin A)⟩

private theorem codes_iso {A B : Type} [Group A] [Group B] [Finite A] [Finite B] {b : ℕ}
    (ha : Nat.card A ≤ b) (hb : Nat.card B ≤ b) (h : boundedCode A ha = boundedCode B hb) :
    Nonempty (A ≃* B) := by
  have hc : Nat.card A = Nat.card B := congrArg (fun x => x.1.val) h
  have ht : HEq (table A (toFin A)) (table B (toFin B)) := (Sigma.mk.inj_iff.mp h).2
  apply table_iso (toFin A) ((toFin B).trans (finCongr hc.symm))
  have htransport : ∀ {m n : ℕ} (h : m = n) (a : A ≃ Fin m) (c : B ≃ Fin n),
      HEq (table A a) (table B c) → table A a = table B (c.trans (finCongr h.symm)) := by
    rintro m _ rfl a c eq
    simpa using eq_of_heq eq
  exact htransport hc (toFin A) (toFin B) ht

private theorem bounded_repeats (G : Type) [Group G] [Finite G] (b : ℕ)
    (hb : ∀ n, Nat.card (tower G n).1 ≤ b) : ∃ i j, i < j ∧ TowerIso G i j := by
  let f (n : ℕ) : Σ k : Fin (b + 1), Fin k.val → Fin k.val → Fin k.val :=
    let _ := (tower G n).2
    let _ := finiteStage G n
    boundedCode (tower G n).1 (hb n)
  obtain ⟨i, j, hne, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hij : TowerIso G i j := by
    let _ := (tower G i).2
    let _ := (tower G j).2
    let _ := finiteStage G i
    let _ := finiteStage G j
    exact codes_iso (hb i) (hb j) hf
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i, j, h, hij⟩
  · exact ⟨j, i, h, iso_symm hij⟩

private theorem tail_representative {G : Type} [Group G] {i j : ℕ} (hij : i < j)
    (h : TowerIso G i j) (n : ℕ) : ∃ k : Fin j, TowerIso G n k.val := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < j
    · let _ := (tower G n).2
      exact ⟨⟨n, hn⟩, ⟨MulEquiv.refl _⟩⟩
    have hu := iso_add h (n - j)
    have eq : j + (n - j) = n := by omega
    rw [eq] at hu
    obtain ⟨k, hk⟩ := ih (i + (n - j)) (by omega)
    exact ⟨k, iso_trans (iso_symm hu) hk⟩

/-- Bounded stage orders force eventual periodicity of stage isomorphism types. -/
theorem bounded_eventually_periodic (G : Type) [Group G] [Finite G] (b : ℕ)
    (hb : ∀ n, Nat.card (tower G n).1 ≤ b) :
    ∃ i p : ℕ, 0 < p ∧ ∀ k, TowerIso G (i + k) (i + k + p) := by
  obtain ⟨i, j, hij, h⟩ := bounded_repeats G b hb
  refine ⟨i, j - i, by omega, fun k => ?_⟩
  have eq : i + k + (j - i) = j + k := by omega
  rw [eq]
  exact iso_add h k

private theorem unbounded_of_nonrepeat (G : Type) [Group G] [Finite G]
    (h : ∀ i j, i < j → ¬ TowerIso G i j) : ∀ b, ∃ n, b < Nat.card (tower G n).1 := by
  intro b
  by_contra hn
  have hb n : Nat.card (tower G n).1 ≤ b := Nat.le_of_not_gt fun ht => hn ⟨n, ht⟩
  obtain ⟨i, j, hij, hh⟩ := bounded_repeats G b hb
  exact h i j hij hh

/-- Unbounded stage orders and infinitely many stage isomorphism types are equivalent. -/
theorem unbounded_iff (G : Type) [Group G] [Finite G] :
    (∀ b : ℕ, ∃ n, b < Nat.card (tower G n).1) ↔
      ∃ f : ℕ → ℕ, ∀ i j, i ≠ j → ¬ TowerIso G (f i) (f j) := by
  classical
  constructor
  · intro h
    let f : ℕ → ℕ := Nat.rec (h 0).choose (fun _ j => (h (Nat.card (tower G j).1)).choose)
    have hs : StrictMono (fun i => Nat.card (tower G (f i)).1) :=
      strictMono_nat_of_lt_succ fun i => (h (Nat.card (tower G (f i)).1)).choose_spec
    refine ⟨f, ?_⟩
    rintro i j hne ⟨e⟩
    let _ := (tower G (f i)).2
    let _ := (tower G (f j)).2
    exact hne (hs.injective (Nat.card_congr e.toEquiv))
  · rintro ⟨f, hf⟩
    intro b
    by_contra hn
    have hb n : Nat.card (tower G n).1 ≤ b := Nat.le_of_not_gt fun ht => hn ⟨n, ht⟩
    obtain ⟨i, j, hij, h⟩ := bounded_repeats G b hb
    let g (n : ℕ) : Fin j := (tail_representative hij h (f n)).choose
    have hg n : TowerIso G (f n) (g n).val := (tail_representative hij h (f n)).choose_spec
    obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite g
    have hd := hg n
    rw [← heq] at hd
    exact hf m n hne (iso_trans (hg m) (iso_symm hd))

/-- Produce a finite automorphism tower whose adjacent stages are never isomorphic. -/
def H1 : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G), ∀ n : ℕ, ¬ TowerIso G n (n + 1)

/-- In a tower with no adjacent repetition, exclude a repetition of period at least two. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], (∀ n : ℕ, ¬ TowerIso G n (n + 1)) →
    ∀ i p : ℕ, 2 ≤ p → ¬ TowerIso G i (i + p)

theorem main : H1 → H2 → type_of% @OMA.S_mo_446759.main := by
  rintro ⟨G, g, fin, ha⟩ hp
  refine ⟨G, g, fin, (unbounded_iff G).mp (unbounded_of_nonrepeat G ?_)⟩
  intro i j hij
  by_cases h : j = i + 1
  · rw [h]
    exact ha i
  · have eq : i + (j - i) = j := by omega
    rw [← eq]
    exact hp G ha i (j - i) (by omega)

end OMA.R_mo_446759_R1

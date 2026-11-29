import OMAStatements.S_mo_82623
import Mathlib

-- Problem mo-82623: the union of a chain of compatible continuous functions on dense subspaces
-- need not be continuous.
-- Upstream: statements/mo-82623.lean (declaration OMA.S_mo_82623.main)
--
-- Counterexample (from an answer on the MathOverflow question, with the points 1/(k+1) in place
-- of 2^(-k)): X = ℝ, Y = Sierpinski space Prop, I = ℕ,
-- X_i = ℝ minus {1/(k+1) : k > i}, f_i x = (x ∉ P) with P = {1/(k+1) : k ∈ ℕ}.
-- On X_i the set where f_i is false is finite, so f_i is continuous, but the union
-- x ↦ (x ∉ P) is not, since Pᶜ is not a neighbourhood of 0.

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_82623.main := by
  intro h
  let P : Set ℝ := {x | ∃ k : ℕ, x = 1 / ((k : ℝ) + 1)}
  let R : ℕ → Set ℝ := fun i => {x | ∃ k : ℕ, i < k ∧ x = 1 / ((k : ℝ) + 1)}
  let Xs : ℕ → Set ℝ := fun i => (R i)ᶜ
  have hinj : ∀ k k' : ℕ, (1 : ℝ) / ((k : ℝ) + 1) = 1 / ((k' : ℝ) + 1) → k = k' := by
    intro k k' hk
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (k' : ℝ) + 1 := by positivity
    rw [div_eq_div_iff h1.ne' h2.ne'] at hk
    exact_mod_cast (by linarith : (k : ℝ) = k')
  let f : ∀ i, Xs i → Prop := fun i x => x.val ∉ P
  have hchain : ∀ i j, Xs i ⊆ Xs j ∨ Xs j ⊆ Xs i := by
    intro i j
    rcases le_total i j with hij | hij
    · left
      intro x hx hxj
      exact hx (by obtain ⟨k, hk, rfl⟩ := hxj; exact ⟨k, lt_of_le_of_lt hij hk, rfl⟩)
    · right
      intro x hx hxi
      exact hx (by obtain ⟨k, hk, rfl⟩ := hxi; exact ⟨k, lt_of_le_of_lt hij hk, rfl⟩)
  have hcover : (⋃ i, Xs i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    rw [Set.mem_iUnion]
    by_cases hx : x ∈ P
    · obtain ⟨k, rfl⟩ := hx
      refine ⟨k, ?_⟩
      rintro ⟨k', hk', hkk⟩
      have := hinj _ _ hkk
      omega
    · refine ⟨0, ?_⟩
      rintro ⟨k', -, hkk⟩
      exact hx ⟨k', hkk⟩
  have hdense : ∀ i, Dense (Xs i) := by
    intro i
    apply Set.Countable.dense_compl ℝ
    have : R i ⊆ Set.range (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) := by
      rintro x ⟨k, -, rfl⟩
      exact ⟨k, rfl⟩
    exact (Set.countable_range _).mono this
  have hcont : ∀ i, Continuous (f i) := by
    intro i
    rw [continuous_Prop]
    let F : Set ℝ := (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) '' (Set.Iic i)
    have hF : F.Finite := (Set.finite_Iic i).image _
    have heq : {x : Xs i | f i x} = Subtype.val ⁻¹' Fᶜ := by
      ext ⟨x, hx⟩
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_compl_iff, f]
      constructor
      · intro hxP hxF
        obtain ⟨k, -, rfl⟩ := hxF
        exact hxP ⟨k, rfl⟩
      · intro hxF hxP
        obtain ⟨k, rfl⟩ := hxP
        apply hxF
        refine ⟨k, ?_, rfl⟩
        by_contra hki
        exact hx ⟨k, by simpa using hki, rfl⟩
    rw [heq]
    exact hF.isClosed.isOpen_compl.preimage continuous_subtype_val
  have hcompat : ∀ i j (x : ℝ) (hi : x ∈ Xs i) (hj : x ∈ Xs j), Xs i ⊆ Xs j →
      f j ⟨x, hj⟩ = f i ⟨x, hi⟩ := fun _ _ _ _ _ _ => rfl
  have hg := h ℝ Prop ℕ Xs f hchain hcover hdense hcont hcompat (fun x => x ∉ P)
    (fun _ _ _ => rfl)
  rw [continuous_Prop] at hg
  have h0 : (0 : ℝ) ∈ {x : ℝ | x ∉ P} := by
    rintro ⟨k, hk⟩
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hev := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (hg.mem_nhds h0)
  obtain ⟨k, hk⟩ := hev.exists
  exact hk ⟨k, rfl⟩

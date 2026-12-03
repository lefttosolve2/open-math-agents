import OMAStatements.S_arxiv_1810_08963

/-!
Full four-part Example4.15 of Matěj Konečný, Semigroup-valued metric
spaces, master's thesis defended June2019, arXiv:1810.08963v2.
Source URL: https://arxiv.org/html/1810.08963v2
This is a defended thesis, not claimed to be a refereed journal article.
Uses: #129183 — canonical definitions and statement by @ignaciobernardo.

Closure and associativity use only tiny kernel computations. The block
classification is a maximality argument: iterates of1 never exceed1,
whereas three copies suffice in {3,4,6,7}. The general metric claim follows
from the sim1 equivalence relation and the triangle inequality, which makes
replacing an endpoint within its ball preserve the <=4 distance type.
All Lean proof code is newly written; no external proof code is copied.
This proves the exact example, not the general classification conjecture.
-/

namespace OMA.S_arxiv_1810_08963

lemma mem_S_iff (a : ℕ) : a ∈ S ↔ a=1 ∨ a=3 ∨ a=4 ∨ a=6 ∨ a=7 := by
  simp [S]

lemma op_closed : ∀ a ∈ S, ∀ b ∈ S, op a b ∈ S := by
  intro a ha b hb
  rcases (mem_S_iff a).mp ha with rfl|rfl|rfl|rfl|rfl <;>
  rcases (mem_S_iff b).mp hb with rfl|rfl|rfl|rfl|rfl <;>
  decide

lemma op_associative : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
    op (op a b) c = op a (op b c) := by
  intro a ha b hb c hc
  rcases (mem_S_iff a).mp ha with rfl|rfl|rfl|rfl|rfl <;>
  rcases (mem_S_iff b).mp hb with rfl|rfl|rfl|rfl|rfl <;>
  rcases (mem_S_iff c).mp hc with rfl|rfl|rfl|rfl|rfl <;>
  decide

lemma op_small {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : op a b ≤ 1 := by
  apply Finset.sup_le
  intro c hc
  change c ≤ 1
  obtain ⟨hcS, hcab⟩ := Finset.mem_filter.mp hc
  rcases (mem_S_iff c).mp hcS with rfl|rfl|rfl|rfl|rfl <;> omega

lemma times_one_le (n : ℕ) : times n 1 ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => norm_num [times]
    | succ n =>
      cases n with
      | zero => norm_num [times]
      | succ n =>
        change op (times (n+1) 1) 1 ≤ 1
        exact op_small (ih (n+1) (by omega)) (by omega)

lemma arch_singleton : IsArchSubsemigroup {1} := by
  refine ⟨?_, ?_, ?_⟩
  · simp [S]
  · intro a ha b hb
    simp only [Finset.mem_singleton] at ha hb
    subst a; subst b
    decide
  · intro a ha b hb
    simp only [Finset.mem_singleton] at ha hb
    subst a; subst b
    exact ⟨1, le_rfl, le_rfl⟩

lemma arch_large : IsArchSubsemigroup {3,4,6,7} := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> norm_num [S]
  · intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl|rfl <;>
    rcases hb with rfl|rfl|rfl|rfl <;> decide
  · intro a ha b hb
    refine ⟨3, by omega, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl|rfl <;>
    rcases hb with rfl|rfl|rfl|rfl <;> decide

lemma arch_with_one {B : Finset ℕ} (h : IsArchSubsemigroup B) (h1 : 1∈B) :
    B ⊆ {1} := by
  intro b hb
  obtain ⟨n, _, hn⟩ := h.2.2 1 h1 b hb
  have hle := hn.trans (times_one_le n)
  have hmem := (mem_S_iff b).mp (h.1 hb)
  simp only [Finset.mem_singleton]
  omega

lemma arch_without_one {B : Finset ℕ} (h : IsArchSubsemigroup B) (h1 : 1∉B) :
    B ⊆ {3,4,6,7} := by
  intro b hb
  have hmem := (mem_S_iff b).mp (h.1 hb)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hmem with rfl|rfl|rfl|rfl|rfl
  · exact (h1 hb).elim
  all_goals omega

lemma blocks (B : Finset ℕ) : IsBlock B ↔ B={1} ∨ B={3,4,6,7} := by
  classical
  constructor
  · intro h
    by_cases h1 : 1∈B
    · exact Or.inl (h.2 {1} arch_singleton (arch_with_one h.1 h1)).symm
    · exact Or.inr (h.2 {3,4,6,7} arch_large (arch_without_one h.1 h1)).symm
  · rintro (rfl|rfl)
    · refine ⟨arch_singleton, ?_⟩
      intro B hB hsub
      exact Finset.Subset.antisymm (arch_with_one hB (hsub (by simp))) hsub
    · refine ⟨arch_large, ?_⟩
      intro B hB hsub
      have h1 : 1∉B := by
        intro hone
        have h3 := arch_with_one hB hone (hsub (by norm_num : 3∈({3,4,6,7}:Finset ℕ)))
        norm_num at h3
      exact Finset.Subset.antisymm (arch_without_one hB h1) hsub

variable {A : Type} {d : A → A → ℕ}

lemma sim_symm (h : IsSMetric d) {x y : A} (hxy : sim1 d x y) : sim1 d y x := by
  rcases hxy with hxy|hxy
  · exact Or.inl hxy.symm
  · exact Or.inr (by rwa [h.2.1 y x])

lemma sim_trans (h : IsSMetric d) {x y z : A}
    (hxy : sim1 d x y) (hyz : sim1 d y z) : sim1 d x z := by
  by_cases hxz : x=z
  · exact Or.inl hxz
  by_cases hxy' : x=y
  · subst y; exact hyz
  by_cases hyz' : y=z
  · subst z; exact hxy
  exact Or.inr ((h.2.2 x y z hxy' hyz' hxz).trans
    (op_small (hxy.resolve_left hxy') (hyz.resolve_left hyz')))

lemma ball_eq (h : IsSMetric d) {x y : A} (hxy : sim1 d x y) : ball d x=ball d y := by
  ext z
  exact ⟨fun hx => sim_trans h (sim_symm h hxy) hx,
    fun hy => sim_trans h hxy hy⟩

lemma cross_not_sim (h : IsSMetric d) {x0 y0 x y : A}
    (hne : ball d x0 ≠ ball d y0) (hx : x∈ball d x0) (hy : y∈ball d y0) :
    ¬ sim1 d x y := by
  intro hxy
  exact hne (ball_eq h (sim_trans h hx (sim_trans h hxy (sim_symm h hy))))

lemma low_op {t : ℕ} (ht : t∈S) (hle : t≤4) : op 1 t≤4 := by
  rcases (mem_S_iff t).mp ht with rfl|rfl|rfl|rfl|rfl
  · decide
  · decide
  · decide
  all_goals omega

lemma low_preserved (h : IsSMetric d) {x x' y : A}
    (hclose : sim1 d x x') (hxy : x≠y) (hx'y : x'≠y) :
    (d x y≤4 ↔ d x' y≤4) := by
  have forward : ∀ x x' : A, sim1 d x x' → x≠y → x'≠y →
      d x y≤4 → d x' y≤4 := by
    intro x x' hc hxy hx'y hlow
    by_cases hxx' : x=x'
    · simpa [← hxx'] using hlow
    have hd1 : d x' x=1 := by
      have hle := hc.resolve_left hxx'
      have hs := (mem_S_iff (d x x')).mp (h.1 x x' hxx')
      rw [h.2.1 x' x]
      omega
    have ht := h.2.2 x' x y (Ne.symm hxx') hxy hx'y
    rw [hd1] at ht
    exact ht.trans (low_op (h.1 x y hxy) hlow)
  exact ⟨forward x x' hclose hxy hx'y,
    forward x' x (sim_symm h hclose) hx'y hxy⟩

lemma ball_types (A : Type) (d : A → A → ℕ) (h : IsSMetric d)
    (x0 y0 : A) (hne : ball d x0≠ball d y0) :
    (∀ x∈ball d x0, ∀ y∈ball d y0, d x y=3 ∨ d x y=4) ∨
    (∀ x∈ball d x0, ∀ y∈ball d y0, d x y=6 ∨ d x y=7) := by
  have hx0 : x0∈ball d x0 := Or.inl rfl
  have hy0 : y0∈ball d y0 := Or.inl rfl
  have cross_ne : ∀ x∈ball d x0, ∀ y∈ball d y0, x≠y := by
    intro x hx y hy heq
    exact cross_not_sim h hne hx hy (Or.inl heq)
  have same : ∀ x∈ball d x0, ∀ y∈ball d y0,
      (d x y≤4 ↔ d x0 y0≤4) := by
    intro x hx y hy
    have h1 := low_preserved h hx (cross_ne x0 hx0 y hy) (cross_ne x hx y hy)
    have h2 := low_preserved h hy (Ne.symm (cross_ne x0 hx0 y0 hy0))
      (Ne.symm (cross_ne x0 hx0 y hy))
    rw [h.2.1 y0 x0, h.2.1 y x0] at h2
    exact h1.symm.trans h2.symm
  by_cases hlow : d x0 y0≤4
  · left
    intro x hx y hy
    have hle := (same x hx y hy).mpr hlow
    have hmem := (mem_S_iff (d x y)).mp (h.1 x y (cross_ne x hx y hy))
    have hnot := cross_not_sim h hne hx hy
    have hbig : ¬ d x y≤1 := fun hd => hnot (Or.inr hd)
    omega
  · right
    intro x hx y hy
    have hgt : ¬ d x y≤4 := fun hd => hlow ((same x hx y hy).mp hd)
    have hmem := (mem_S_iff (d x y)).mp (h.1 x y (cross_ne x hx y hy))
    omega

theorem full_target :
    (∀ a∈S, ∀ b∈S, op a b∈S) ∧
    (∀ a∈S, ∀ b∈S, ∀ c∈S, op (op a b) c=op a (op b c)) ∧
    (∀ B : Finset ℕ, IsBlock B ↔ B={1} ∨ B={3,4,6,7}) ∧
    (∀ (A : Type) (d : A → A → ℕ), IsSMetric d → ∀ x0 y0 : A,
      ball d x0≠ball d y0 →
      (∀ x∈ball d x0, ∀ y∈ball d y0, d x y=3 ∨ d x y=4) ∨
      (∀ x∈ball d x0, ∀ y∈ball d y0, d x y=6 ∨ d x y=7)) :=
  ⟨op_closed, op_associative, blocks, ball_types⟩

end OMA.S_arxiv_1810_08963

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_08963.main :=
  OMA.S_arxiv_1810_08963.full_target

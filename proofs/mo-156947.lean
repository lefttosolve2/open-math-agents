import OMAStatements.S_mo_156947
import Mathlib

namespace OMA.S_mo_156947

theorem run_eq {α : Type} (test : α → Bool) (l : List α) :
    run test l = (l.all test, l.length) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [run, ih]

theorem rootIso_refl {V : Type} (G : SimpleGraph V) (v : V) : RootIso G v v :=
  ⟨RelIso.refl _, rfl⟩

theorem rootIso_symm {V : Type} {G : SimpleGraph V} {v w : V} (h : RootIso G v w) :
    RootIso G w v := by
  obtain ⟨f, rfl⟩ := h
  exact ⟨f.symm, f.symm_apply_apply v⟩

theorem rootIso_trans {V : Type} {G : SimpleGraph V} {u v w : V} (h1 : RootIso G u v)
    (h2 : RootIso G v w) : RootIso G u w := by
  obtain ⟨f, rfl⟩ := h1
  obtain ⟨g, rfl⟩ := h2
  exact ⟨f.trans g, rfl⟩

theorem part1 (n : ℕ) (G : SimpleGraph (Fin n)) (ask : Fin n → Fin n → Bool)
    (h : ∀ v w, ask v w = true ↔ RootIso G v w) :
    (vtAlg ask).2 = n - 1 ∧ ((vtAlg ask).1 = true ↔ ∀ v w, RootIso G v w) := by
  cases n with
  | zero =>
    refine ⟨rfl, ?_⟩
    constructor
    · intro _ v
      exact v.elim0
    · intro _
      rfl
  | succ k =>
    simp only [vtAlg, run_eq]
    refine ⟨by simp, ?_⟩
    rw [List.all_eq_true]
    constructor
    · intro hall v w
      have h0 : ∀ u : Fin (k + 1), RootIso G 0 u := by
        intro u
        refine Fin.cases ?_ ?_ u
        · exact rootIso_refl G 0
        · intro i
          exact (h 0 i.succ).1 (hall i (List.mem_finRange i))
      exact rootIso_trans (rootIso_symm (h0 v)) (h0 w)
    · intro hall i _
      exact (h 0 i.succ).2 (hall 0 i.succ)

theorem length_product' {α β : Type} (l₁ : List α) (l₂ : List β) :
    (l₁.product l₂).length = l₁.length * l₂.length := List.length_product l₁ l₂

theorem words_length {n : ℕ} (C : Cert n) : (words C).length = 1 + n + n * n := by
  simp [words, length_product']
  omega

theorem program_length (n : ℕ) : (program n).length = 2 * n + 2 * n ^ 3 := by
  simp [program, length_product']
  ring

theorem verify_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Cert n) :
    (verify G C).1 = true ↔
      (∀ a, C.2.2 C.1 a = a ∧ C.2.2 a C.1 = a) ∧
      (∀ a, C.2.2 (C.2.1 a) a = C.1 ∧ C.2.2 a (C.2.1 a) = C.1) ∧
      (∀ a b c, C.2.2 (C.2.2 a b) c = C.2.2 a (C.2.2 b c)) ∧
      (∀ a b c, G.Adj (C.2.2 a b) (C.2.2 a c) ↔ G.Adj b c) := by
  simp only [verify, run_eq, program, List.all_append, List.all_map, Bool.and_eq_true,
    List.all_eq_true, List.mem_finRange, Function.comp_apply, localTest, decide_eq_true_eq,
    Prod.forall, List.pair_mem_product, forall_const, true_and, and_assoc]

def certGroup {n : ℕ} (e : Fin n) (inv : Fin n → Fin n) (m : Fin n → Fin n → Fin n)
    (h1 : ∀ a, m e a = a ∧ m a e = a) (h2 : ∀ a, m (inv a) a = e ∧ m a (inv a) = e)
    (h3 : ∀ a b c, m (m a b) c = m a (m b c)) : Group (Fin n) :=
  @Group.ofLeftAxioms (Fin n) ⟨m⟩ ⟨inv⟩ ⟨e⟩ h3 (fun a => (h1 a).1) (fun a => (h2 a).1)

theorem cayley_forward {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {K : Type}
    [Group K] (f : Fin n ≃ K) (S : Set K)
    (h3 : ∀ x y, G.Adj x y ↔ (f x)⁻¹ * f y ∈ S) : ∃ C : Cert n, (verify G C).1 = true := by
  refine ⟨(f.symm 1, fun a => f.symm (f a)⁻¹, fun a b => f.symm (f a * f b)), ?_⟩
  rw [verify_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    simp
  · intro a
    simp
  · intro a b c
    simp [mul_assoc]
  · intro a b c
    rw [h3, h3]
    simp only [Equiv.apply_symm_apply]
    have hk : (f a * f b)⁻¹ * (f a * f c) = (f b)⁻¹ * f c := by group
    rw [hk]

theorem cayley_backward {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Cert n)
    (h : (verify G C).1 = true) : IsCayley G := by
  rw [verify_iff] at h
  obtain ⟨e, inv, m⟩ := C
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  refine ⟨Fin n, certGroup e inv m h1 h2 h3, Equiv.refl _, {a | G.Adj e a}, ?_⟩
  show ¬ G.Adj e e ∧ (∀ a, G.Adj e a ↔ G.Adj e (inv a)) ∧
    ∀ x y, G.Adj x y ↔ G.Adj e (m (inv x) y)
  refine ⟨G.irrefl, ?_, ?_⟩
  · intro a
    have h5 := h4 a e (inv a)
    rw [(h1 a).2, (h2 a).2] at h5
    rw [← h5]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  · intro x y
    have h5 := h4 (inv x) x y
    rw [(h2 x).1] at h5
    exact h5.symm

end OMA.S_mo_156947

theorem OMA.solution : type_of% @OMA.S_mo_156947.main := by
  refine ⟨OMA.S_mo_156947.part1, ?_⟩
  intro n G _
  refine ⟨fun C => ⟨OMA.S_mo_156947.words_length C, ?_⟩, ?_⟩
  · simp only [OMA.S_mo_156947.verify, OMA.S_mo_156947.run_eq]
    exact OMA.S_mo_156947.program_length n
  · constructor
    · rintro ⟨K, g, f, S, _, _, h3⟩
      exact @OMA.S_mo_156947.cayley_forward n G _ K g f S h3
    · rintro ⟨C, hC⟩
      exact OMA.S_mo_156947.cayley_backward G C hC

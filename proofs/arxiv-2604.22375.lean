import OMAStatements.S_arxiv_2604_22375
import Mathlib

def OMA.wpDFA (G : Type) [Group G] (S : Set G) : DFA S G :=
  ⟨fun g s => g * (s : G), 1, {1}⟩

lemma OMA.wpDFA_evalFrom (G : Type) [Group G] (S : Set G) (w : List S) (g : G) :
    (OMA.wpDFA G S).evalFrom g w = g * (w.map ((↑) : S → G)).prod := by
  induction w generalizing g with
  | nil => rw [DFA.evalFrom_nil, List.map_nil, List.prod_nil, mul_one]
  | cons s w ih =>
    rw [DFA.evalFrom_cons, ih, List.map_cons, List.prod_cons]
    show g * (s : G) * _ = g * ((s : G) * _)
    rw [mul_assoc]

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_22375.main := by
  intro G _ S hS hinv hsurj
  have hφ : ∀ w : List S, FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList w) =
      (w.map ((↑) : S → G)).prod := fun w => FreeMonoid.lift_ofList _ w
  constructor
  · rintro ⟨σ, hσ, M, hM⟩
    have hword : ∀ g : G, ∃ w : List S, (w.map ((↑) : S → G)).prod = g := by
      intro g
      obtain ⟨x, hx⟩ := hsurj g
      refine ⟨FreeMonoid.toList x, ?_⟩
      rw [← hφ, FreeMonoid.ofList_toList, hx]
    choose wd hwd using hword
    have hmem : ∀ w : List S, w ∈ M.accepts ↔ (w.map ((↑) : S → G)).prod = 1 := by
      intro w
      have h := Set.ext_iff.1 hM w
      refine h.trans ?_
      show FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList w) = 1 ↔ _
      rw [hφ]
    have hinj : Function.Injective (fun g : G => M.eval (wd g)) := by
      intro g h hgh
      have hgh' : M.eval (wd g) = M.eval (wd h) := hgh
      have h1 : wd g ++ wd g⁻¹ ∈ M.accepts := by
        rw [hmem, List.map_append, List.prod_append, hwd, hwd, mul_inv_cancel]
      have h2 : wd h ++ wd g⁻¹ ∈ M.accepts := by
        have e1 : M.eval (wd g ++ wd g⁻¹) = M.evalFrom (M.eval (wd g)) (wd g⁻¹) :=
          M.evalFrom_of_append _ _ _
        have e2 : M.eval (wd h ++ wd g⁻¹) = M.evalFrom (M.eval (wd h)) (wd g⁻¹) :=
          M.evalFrom_of_append _ _ _
        have h1' : M.eval (wd g ++ wd g⁻¹) ∈ M.accept := h1
        show M.eval (wd h ++ wd g⁻¹) ∈ M.accept
        rw [e2, ← hgh', ← e1]
        exact h1'
      rw [hmem, List.map_append, List.prod_append, hwd, hwd] at h2
      exact (mul_inv_eq_one.1 h2).symm
    haveI : Finite σ := @Finite.of_fintype σ hσ
    exact Finite.of_injective _ hinj
  · intro hfin
    refine ⟨G, Fintype.ofFinite G, OMA.wpDFA G S, ?_⟩
    apply Set.ext
    intro w
    show (OMA.wpDFA G S).evalFrom 1 w ∈ ({1} : Set G) ↔
      FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList w) = 1
    rw [OMA.wpDFA_evalFrom, one_mul, Set.mem_singleton_iff, hφ]

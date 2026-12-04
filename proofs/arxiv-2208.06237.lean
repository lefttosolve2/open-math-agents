import OMAStatements.S_arxiv_2208_06237

namespace OMA.P_arxiv_2208_06237

open OMA.S_arxiv_2208_06237

private lemma val_ne_top_of_unit {K : Type*} [Field K] {k : ℕ}
    (v : AddValuation K (Value k)) (g : Kˣ) : v (g : K) ≠ ⊤ := by
  intro htop
  have h1 : v (1 : K) = 0 := v.map_one
  have hmul : v ((g : K) * (g⁻¹ : Kˣ)) = v (g : K) + v (g⁻¹ : Kˣ) := v.map_mul _ _
  rw [Units.mul_inv, h1, htop, WithTop.top_add] at hmul
  exact WithTop.zero_ne_top hmul

private lemma val_eq_some_eval {K : Type*} [Field K] {k : ℕ}
    (v : AddValuation K (Value k)) (g : Kˣ) :
    v (g : K) = ((toLex (eval v g) : Lex (Fin k → ℝ)) : Value k) := by
  have hne := val_ne_top_of_unit v g
  cases hv : v (g : K) with
  | none => exact (hne hv).elim
  | some x =>
    dsimp only [eval]
    rw [hv]
    rfl

theorem solution : type_of% @OMA.S_arxiv_2208_06237.main := by
  intro K _ k S f
  let _ : TopologicalSpace S := tropicalTopology S
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_mem_nhds]
  intro v hv
  have hvf_pos : (0 : Value k) < v.val (f : K) := not_le.mp hv
  have hf_add1_ne : (f : K) + 1 ≠ 0 := by
    intro h0
    have hf_neg1 : (f : K) = -1 := eq_neg_of_add_eq_zero_left h0
    have hv_neg1 : v.val (-1 : K) = 0 := by
      rw [v.val.map_neg, v.val.map_one]
    rw [hf_neg1, hv_neg1] at hvf_pos
    exact lt_irrefl 0 hvf_pos
  let g : Kˣ := Units.mk0 ((f : K) + 1) hf_add1_ne
  have heval_cont : ∀ h : Kˣ, Continuous (fun w : S => eval w.val h) := fun h => by
    change @Continuous S (Fin k → ℝ) (tropicalTopology S) _ (fun w : S => eval w.val h)
    unfold tropicalTopology
    exact (continuous_apply h).comp
      (continuous_induced_dom (f := fun v : S => fun g : Kˣ => eval v.val g))
  let U : Set S := {w : S | eval w.val f ≠ eval w.val g ∧ eval w.val f ≠ 0}
  have hU_open : IsOpen U :=
    (isOpen_ne_fun (heval_cont f) (heval_cont g)).inter
      (isOpen_ne_fun (heval_cont f) continuous_const)
  have hvU : v ∈ U := by
    refine ⟨?_, ?_⟩
    · have hvg : v.val (g : K) = 0 := by
        change v.val ((f : K) + 1) = 0
        have h1 : v.val (1 : K) < v.val (f : K) := by rwa [v.val.map_one]
        rw [add_comm, v.val.map_add_of_distinct_val h1.ne, min_eq_left h1.le, v.val.map_one]
      intro heq
      have hval_eq : v.val (f : K) = v.val (g : K) := by
        rw [val_eq_some_eval v.val f, val_eq_some_eval v.val g, heq]
      rw [hvg] at hval_eq
      exact hvf_pos.ne' hval_eq
    · intro heq
      have hval0 : v.val (f : K) = 0 := by
        rw [val_eq_some_eval v.val f, heq]; rfl
      exact hvf_pos.ne' hval0
  have hU_sub : U ⊆ {w : S | w.val (f : K) ≤ 0}ᶜ := by
    intro w ⟨hfg, hf0⟩ hle
    have hle' : w.val (f : K) ≤ 0 := hle
    rcases lt_or_eq_of_le hle' with hlt | heq0
    · have h1 : w.val (f : K) < w.val (1 : K) := by rwa [w.val.map_one]
      have hwg : w.val (g : K) = w.val (f : K) := by
        change w.val ((f : K) + 1) = w.val (f : K)
        rw [w.val.map_add_of_distinct_val h1.ne, min_eq_left h1.le]
      rw [val_eq_some_eval w.val g, val_eq_some_eval w.val f] at hwg
      have hlex : toLex (eval w.val g) = toLex (eval w.val f) := WithTop.coe_injective hwg
      exact hfg (congrArg ofLex hlex).symm
    · rw [val_eq_some_eval w.val f] at heq0
      have hlex : toLex (eval w.val f) = (0 : Lex (Fin k → ℝ)) := WithTop.coe_injective heq0
      exact hf0 (congrArg ofLex hlex)
  exact Filter.mem_of_superset (hU_open.mem_nhds hvU) hU_sub

end OMA.P_arxiv_2208_06237

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_06237.main :=
  OMA.P_arxiv_2208_06237.solution

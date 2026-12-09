import OMAReductions.R_mo_264127_R2

-- Credit: @DTitovAI for extending the edge map to a permutation, and @Rexarrior
-- for the coefficientwise criterion. Collapsed contacts are skipped in the induction.
open OMA.S_mo_264127
variable {V : Type}

private theorem summableWords [Fintype V] (R : V → V → Prop) (x y : V) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun k : ℕ => (successes R x y k : ℝ) * t ^ k / k.factorial) := by
  classical
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    (Real.summable_pow_div_factorial ((Fintype.card V : ℝ)^2 * t))
  rw [mul_pow]
  gcongr
  norm_cast
  simpa [successes, Fintype.card_fun, Fintype.card_prod, sq] using
    Finset.card_filter_le (s := Finset.univ) (p := fun w => hit R x y k w)

private theorem liftWord {R T : V → V → Prop} (q : V → V) (σ : Equiv.Perm (V × V))
    (h : ∀ a b, R a b → q a = q b ∨ σ (a,b) = (q a,q b) ∧ T (q a) (q b))
    {x y : V} {k} {w : Fin k → V × V} :
    hit R x y k w → hit T (q x) (q y) k (fun j => σ (w j)) := by
  induction k generalizing x with
  | zero => exact congrArg q
  | succ k ih =>
    rintro (skip | ⟨rfl, edge, rest⟩)
    · exact Or.inl (ih skip)
    · rcases h _ _ edge with eq | ⟨eq, adj⟩
      · exact Or.inl (eq ▸ ih rest)
      · have he : σ (w 0) = (q (w 0).1, q (w 0).2) := eq
        refine Or.inr ⟨(congrArg Prod.fst he).symm, by simpa [he] using adj, ?_⟩
        change hit T (σ (w 0)).2 (q y) k (fun j => σ (Fin.tail w j))
        simpa only [he] using ih rest

theorem OMA.solution : OMA.R_mo_264127_R2.H1 := by
  classical
  intro V _ R T q adj inj x y t ht
  let E := {e : V × V // R e.1 e.2 ∧ q e.1 ≠ q e.2}
  let f : E → V × V := fun e => (q e.val.1, q e.val.2)
  have hf : Function.Injective f := by
    intro a b eq
    exact Subtype.ext (Prod.ext_iff.mpr (inj _ _ _ _ a.2.1 b.2.1 a.2.2
      (congrArg Prod.fst eq) (congrArg Prod.snd eq)))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Subtype.val : E → V × V) f
    Subtype.val_injective hf
  have lift : ∀ a b, R a b → q a = q b ∨ σ (a,b) = (q a,q b) ∧ T (q a) (q b) := by
    intro a b hab
    by_cases eq : q a = q b
    · exact Or.inl eq
    · exact Or.inr ⟨hσ ⟨(a,b),hab,eq⟩, adj _ _ hab eq⟩
  unfold prob
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (summableWords R x y ht).tsum_le_tsum _ (summableWords T (q x) (q y) ht)
  intro k
  gcongr
  apply Finset.card_le_card_of_injOn (fun w j => σ (w j))
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, liftWord q σ lift (Finset.mem_filter.mp hw).2⟩
  · intro a _ b _ eq
    exact funext fun i => σ.injective (congrFun eq i)

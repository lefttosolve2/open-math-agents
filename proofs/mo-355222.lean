import OMAStatements.S_mo_355222

namespace OMA.X_mo_355222

open Filter Topology OMA.S_mo_355222

private theorem tendsto_mono_tail (f : ℕ → ℝ) (A : Set ℕ) (hA : A.Infinite)
    (N : ℕ) (hmono : MonotoneOn f (A ∩ Set.Ici N))
    (hbound : ∃ C : ℝ, ∀ n, |f n| ≤ C) :
    ∃ l, Tendsto f (atTop ⊓ 𝓟 A) (𝓝 l) := by
  let B := A ∩ Set.Ici N
  obtain ⟨i, hi, hNi⟩ := hA.exists_gt N
  have hne : (f '' B).Nonempty := ⟨f i, ⟨i, ⟨hi, hNi.le⟩, rfl⟩⟩
  obtain ⟨C, hC⟩ := hbound
  have hb : BddAbove (f '' B) := ⟨C, by
    rintro _ ⟨n, _, rfl⟩
    exact (le_abs_self _).trans (hC n)⟩
  refine ⟨sSup (f '' B), tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro b hb'
    obtain ⟨_, ⟨j, hj, rfl⟩, hbj⟩ := exists_lt_of_lt_csSup hne hb'
    rw [eventually_inf_principal, eventually_atTop]
    exact ⟨j, fun k hjk hk => hbj.trans_le (hmono hj ⟨hk, hj.2.trans hjk⟩ hjk)⟩
  · intro b hb'
    rw [eventually_inf_principal, eventually_atTop]
    exact ⟨N, fun k hNk hk => (le_csSup hb ⟨k, ⟨hk, hNk⟩, rfl⟩).trans_lt hb'⟩

private theorem mono_anti_sequence (f : ℕ → ℝ) :
    ∃ A : Set ℕ, A.Infinite ∧ (MonotoneOn f A ∨ AntitoneOn f A) := by
  classical
  let P : Set ℕ := {n | ∀ m ≥ n, f m ≤ f n}
  by_cases hp : P.Infinite
  · exact ⟨P, hp, Or.inr fun i hi j _ hij => hi j hij⟩
  · obtain ⟨N, hN⟩ := (Set.not_infinite.mp hp).bddAbove
    have hex (n : {j : ℕ // N < j}) : ∃ m : {j : ℕ // N < j}, n.val < m.val ∧ f n < f m := by
      have hn : n.val ∉ P := fun h => n.prop.not_ge (hN h)
      change ¬ (∀ m ≥ n.val, f m ≤ f n) at hn
      push Not at hn
      obtain ⟨m, hnm, hfm⟩ := hn
      have hlt : n.val < m := lt_of_le_of_ne hnm (by
        intro he
        exact hfm.ne (by rw [he]))
      exact ⟨⟨m, n.prop.trans hlt⟩, hlt, hfm⟩
    choose step hstep hfstep using hex
    let start : {j : ℕ // N < j} := ⟨N + 1, by omega⟩
    let b (k : ℕ) := (step^[k] start).val
    have hb : StrictMono b := strictMono_nat_of_lt_succ (fun k => by
      simpa only [b, Function.iterate_succ_apply'] using hstep (step^[k] start))
    have hfb : Monotone (f ∘ b) := monotone_nat_of_le_succ (fun k => by
      simpa only [Function.comp_apply, b, Function.iterate_succ_apply'] using
        (hfstep (step^[k] start)).le)
    refine ⟨Set.range b, Set.infinite_range_of_injective hb.injective, Or.inl ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hfb (hb.le_iff_le.mp hij)

theorem solve : type_of% @OMA.S_mo_355222.main := by
  constructor
  · intro κ hM f hb
    obtain ⟨A, hA, hm⟩ := hM f
    refine ⟨A, hA, fun α => ?_⟩
    obtain ⟨N, h | h⟩ := hm α
    · exact tendsto_mono_tail _ A hA N h (hb α)
    · have h' : MonotoneOn (fun n => -f n α) (A ∩ Set.Ici N) :=
        fun i hi j hj hij => neg_le_neg (h hi hj hij)
      obtain ⟨l, hl⟩ := tendsto_mono_tail _ A hA N h' (by simpa only [abs_neg] using hb α)
      exact ⟨-l, by simpa only [neg_neg] using hl.neg⟩
  · intro hall
    have hm : M Unit := by
      intro f
      obtain ⟨A, hA, h⟩ := mono_anti_sequence (fun n => f n ())
      refine ⟨A, hA, fun α => ?_⟩
      cases α
      exact ⟨0, h.elim (fun h => Or.inl (h.mono Set.inter_subset_left))
        (fun h => Or.inr (h.mono Set.inter_subset_left))⟩
    obtain ⟨A, hA, hlim⟩ := hall Unit hm (fun n _ => (n : ℝ))
      (fun n => ⟨|(n : ℝ)|, by simp⟩)
    obtain ⟨l, hl⟩ := hlim ()
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (eventually_inf_principal.mp ((tendsto_order.mp hl).2 (l+1) (by linarith)))
    obtain ⟨n, hn⟩ := exists_nat_gt (l+1)
    obtain ⟨j, hjA, hj⟩ := hA.exists_gt (max N n)
    have h₁ : (j : ℝ) < l+1 := hN j (le_trans (le_max_left _ _) hj.le) hjA
    have h₂ : (n : ℝ) ≤ j := by exact_mod_cast le_trans (le_max_right N n) hj.le
    linarith

end OMA.X_mo_355222

theorem OMA.solution : type_of% @OMA.S_mo_355222.main :=
  OMA.X_mo_355222.solve

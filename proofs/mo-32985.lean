import OMAStatements.S_mo_32985

open OMA.S_mo_32985

namespace OMA.P_mo_32985

private def CopyIn {U V : Type} (G : SimpleGraph U) (F : SimpleGraph V) (A : Finset V) :
    Prop :=
  ∃ e : U ↪ V, (∀ x, e x ∈ A) ∧ (∀ x y, F.Adj (e x) (e y) ↔ G.Adj x y)

private def lexGraph {U V : Type} (G : SimpleGraph U) (F : SimpleGraph V) :
    SimpleGraph (U × V) where
  Adj p q := G.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ F.Adj p.2 q.2)
  symm := ⟨fun _ _ h => h.elim (fun hG => Or.inl hG.symm)
    (fun hF => Or.inr ⟨hF.1.symm, hF.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun hG => G.loopless.irrefl _ hG)
    (fun hF => F.loopless.irrefl _ hF.2)⟩

/-- A subset without a copy misses a whole fiber, and each fiber avoids the same graph. -/
private theorem fiber_bound {m : ℕ} (G : SimpleGraph (Fin m)) {V : Type}
    (F : SimpleGraph V) (b : ℕ)
    (hF : ∀ A : Finset V, ¬ CopyIn G F A → A.card ≤ b)
    (A : Finset (Fin m × V)) (hA : ¬ CopyIn G (lexGraph G F) A) :
    A.card ≤ (m - 1) * b := by
  classical
  have hempty : ∃ i : Fin m, ¬ ∃ v : V, (i, v) ∈ A := by
    by_contra! h
    choose v hv using h
    apply hA
    refine ⟨⟨fun i => (i, v i), fun _ _ h => congrArg Prod.fst h⟩, hv, ?_⟩
    intro i j
    change (G.Adj i j ∨ (i = j ∧ F.Adj (v i) (v j))) ↔ G.Adj i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  obtain ⟨j, hj⟩ := hempty
  let fiber (i : Fin m) := A.filter fun p => p.1 = i
  have hcard : A.card = ∑ i : Fin m, (fiber i).card :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (fun _ _ => Finset.mem_univ _)
  have hzero : (fiber j).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨i, v⟩ hv
    obtain ⟨hvA, hij⟩ := Finset.mem_filter.mp hv
    change i = j at hij
    subst i
    exact hj ⟨v, hvA⟩
  have hle (i : Fin m) : (fiber i).card ≤ b := by
    have hinj : Set.InjOn Prod.snd (fiber i : Set (Fin m × V)) := by
      intro p hp q hq heq
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) heq
    rw [← Finset.card_image_of_injOn hinj]
    apply hF
    rintro ⟨e, he, hAdj⟩
    apply hA
    refine ⟨⟨fun x => (i, e x), fun _ _ h => e.injective (congrArg Prod.snd h)⟩, ?_, ?_⟩
    · intro x
      obtain ⟨⟨j', v⟩, hp, hv⟩ := Finset.mem_image.mp (he x)
      obtain ⟨hpA, hji⟩ := Finset.mem_filter.mp hp
      change j' = i at hji
      change v = e x at hv
      change (i, e x) ∈ A
      simpa only [← hji, ← hv] using hpA
    · intro x y
      change (G.Adj i i ∨ (i = i ∧ F.Adj (e x) (e y))) ↔ G.Adj x y
      simpa using hAdj x y
  rw [hcard, ← Finset.sum_erase_add _ _ (Finset.mem_univ j), hzero, add_zero]
  calc
    ∑ i ∈ Finset.univ.erase j, (fiber i).card ≤ ∑ _i ∈ Finset.univ.erase j, b :=
      Finset.sum_le_sum fun i _ => hle i
    _ = (m - 1) * b := by simp

private theorem denseHost {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) :
    ∃ (V : Type) (_inst : Fintype V) (F : SimpleGraph V),
      Fintype.card V = 2 * m ^ n ∧
      ∀ A : Finset V, ¬ CopyIn G F A → A.card ≤ 2 * (m - 1) ^ n := by
  induction n with
  | zero =>
    refine ⟨Bool, inferInstance, ⊥, by simp, ?_⟩
    intro A _
    simpa using (Finset.card_le_univ A)
  | succ n ih =>
    obtain ⟨V, inst, F, hV, hF⟩ := ih
    let : Fintype V := inst
    refine ⟨Fin m × V, inferInstance, lexGraph G F, ?_, ?_⟩
    · simp [hV, pow_succ, mul_assoc, mul_comm]
    · intro A hA
      simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
        fiber_bound G F _ hF A hA

end OMA.P_mo_32985

open OMA.P_mo_32985

theorem OMA.solution : type_of% @OMA.S_mo_32985.main := by
  classical
  refine ⟨fun _ _ H => splitClass H, fun _ _ _ => Iff.rfl, ?_⟩
  intro m G
  by_cases hm : m = 0
  · subst m
    refine ⟨Fin 0, inferInstance, ⊥, by simp, fun _ _ => ?_⟩
    exact ⟨Function.Embedding.refl _, (fun x _ => Fin.elim0 x), Or.inr (fun x _ => Fin.elim0 x)⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hratio : ((m - 1 : ℕ) : ℝ) / (m : ℝ) < 1 :=
    (div_lt_one hmpos).mpr (by exact_mod_cast (show m - 1 < m by omega))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hratio
  rw [div_pow, div_lt_iff₀ (pow_pos hmpos _)] at hn
  have hsmall : 2 * (m - 1) ^ n < m ^ n := by
    exact_mod_cast (show (2 : ℝ) * ((m - 1 : ℕ) : ℝ) ^ n < (m : ℝ) ^ n by linarith)
  obtain ⟨V, inst, F, hV, hF⟩ := denseHost G n
  let : Fintype V := inst
  refine ⟨V, inst, F, ?_, ?_⟩
  · rw [hV]
    exact ⟨m ^ n, two_mul _⟩
  · intro H hH
    obtain ⟨A, hhalf, hclique, _⟩ := hH
    have hcopy : CopyIn G F A := by
      by_contra h
      have hbound := hF A h
      omega
    obtain ⟨e, he, hAdj⟩ := hcopy
    exact ⟨e, hAdj, Or.inl (fun x y hxy => hclique _ (he x) _ (he y)
      (fun heq => hxy (e.injective heq)))⟩

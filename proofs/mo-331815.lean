import OMAStatements.S_mo_331815

-- Problem: mo-331815
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_331815.main := by
  intro n m
  have hS : ∀ (m : ℕ) (a : ℤ), a ∈ OMA.S_mo_331815.radiusCoords m ↔ a.natAbs ^ 2 ≤ m := by
    intro m a
    unfold OMA.S_mo_331815.radiusCoords
    rw [Finset.mem_map, ← Nat.le_sqrt']
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      show ((i : ℤ) - (m.sqrt : ℤ)).natAbs ≤ m.sqrt
      omega
    · intro h
      refine ⟨(a + m.sqrt).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        omega
      · show (((a + m.sqrt).toNat : ℕ) : ℤ) - (m.sqrt : ℤ) = a
        omega
  have hfin : ∀ n m, Finite (OMA.S_mo_331815.latticeBall n m) := by
    intro n m
    have hsub : {x : Fin n → ℤ | (∑ i, (x i).natAbs ^ 2) ≤ m} ⊆ Set.univ.pi (fun _ : Fin n => Set.Icc (-(m:ℤ)) m) := by
      intro x hx i _
      have hx' : (∑ i, (x i).natAbs ^ 2) ≤ m := hx
      have h1 : (x i).natAbs ^ 2 ≤ ∑ i, (x i).natAbs ^ 2 := Finset.single_le_sum (f := fun i => (x i).natAbs ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : (x i).natAbs ≤ (x i).natAbs ^ 2 := Nat.le_self_pow (by norm_num) _
      have h3 : (x i).natAbs ≤ m := le_trans h2 (le_trans h1 hx')
      show x i ∈ Set.Icc (-(m:ℤ)) (m:ℤ)
      rw [Set.mem_Icc]
      constructor
      · omega
      · omega
    exact (Set.Finite.subset (Set.Finite.pi (fun _ => Set.finite_Icc _ _)) hsub).to_subtype
  have hstep : ∀ n m, Nat.card (OMA.S_mo_331815.latticeBall (n+1) m) = ∑ a ∈ OMA.S_mo_331815.radiusCoords m, Nat.card (OMA.S_mo_331815.latticeBall n (m - a.natAbs ^ 2)) := by
    intro n m
    have hfin1 := hfin (n+1) m
    have hsum : ∀ x : Fin (n+1) → ℤ, (∑ i, (x i).natAbs ^ 2) = (x 0).natAbs ^ 2 + ∑ i : Fin n, (x i.succ).natAbs ^ 2 := fun x => Fin.sum_univ_succ _
    have hmem : ∀ x : OMA.S_mo_331815.latticeBall (n+1) m, x.1 0 ∈ OMA.S_mo_331815.radiusCoords m := by
      intro x
      rw [hS]
      have h := x.2
      rw [hsum] at h
      omega
    obtain ⟨f, hf⟩ : ∃ f : OMA.S_mo_331815.latticeBall (n+1) m → ↥(OMA.S_mo_331815.radiusCoords m), ∀ x, (f x).1 = x.1 0 := ⟨fun x => ⟨x.1 0, hmem x⟩, fun x => rfl⟩
    have hfib : ∀ a : ↥(OMA.S_mo_331815.radiusCoords m), Nat.card {x : OMA.S_mo_331815.latticeBall (n+1) m // f x = a} = Nat.card (OMA.S_mo_331815.latticeBall n (m - a.1.natAbs ^ 2)) := by
      intro a
      have ha : a.1.natAbs ^ 2 ≤ m := (hS m a.1).mp a.2
      have h1 : ∀ x : OMA.S_mo_331815.latticeBall (n+1) m, f x = a → (∑ i : Fin n, (x.1 i.succ).natAbs ^ 2) ≤ m - a.1.natAbs ^ 2 := by
        intro x hx
        have h := x.2
        rw [hsum] at h
        have h0 : x.1 0 = a.1 := (hf x).symm.trans (congrArg Subtype.val hx)
        rw [h0] at h
        omega
      have h2 : ∀ y : OMA.S_mo_331815.latticeBall n (m - a.1.natAbs ^ 2), (∑ i, ((Fin.cons a.1 y.1 : Fin (n+1) → ℤ) i).natAbs ^ 2) ≤ m := by
        intro y
        rw [hsum]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have h := y.2
        omega
      apply Nat.card_congr
      refine Equiv.mk (fun x => (Subtype.mk (fun i => x.1.1 i.succ) (h1 x.1 x.2) : OMA.S_mo_331815.latticeBall n (m - a.1.natAbs ^ 2))) (fun y => Subtype.mk (Subtype.mk (Fin.cons a.1 y.1) (h2 y) : OMA.S_mo_331815.latticeBall (n+1) m) (Subtype.ext ((hf _).trans rfl))) ?_ ?_
      · rintro ⟨x, hx⟩
        apply Subtype.ext
        apply Subtype.ext
        show Fin.cons a.1 (fun i => x.1 i.succ) = x.1
        have h0 : x.1 0 = a.1 := (hf x).symm.trans (congrArg Subtype.val hx)
        rw [← h0]
        exact Fin.cons_self_tail x.1
      · intro y
        apply Subtype.ext
        funext i
        rfl
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, ← Finset.sum_coe_sort (OMA.S_mo_331815.radiusCoords m)]
    exact Fintype.sum_congr _ _ hfib
  have hmain : ∀ n m, Nat.card (OMA.S_mo_331815.latticeBall n m) = OMA.S_mo_331815.ballCount n m := by
    intro n
    induction n with
    | zero =>
      intro m
      show Nat.card (OMA.S_mo_331815.latticeBall 0 m) = 1
      exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => Subtype.ext (funext fun i => i.elim0)⟩, ⟨(Subtype.mk (fun i => i.elim0) (by simp) : OMA.S_mo_331815.latticeBall 0 m)⟩⟩
    | succ n ih =>
      intro m
      rw [hstep]
      show _ = ∑ a ∈ OMA.S_mo_331815.radiusCoords m, OMA.S_mo_331815.ballCount n (m - a.natAbs ^ 2)
      exact Finset.sum_congr rfl (fun a _ => ih _)
  have hfin2 := hfin n m
  exact ⟨nonempty_fintype _, hmain n m⟩

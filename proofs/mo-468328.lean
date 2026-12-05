import OMAStatements.S_mo_468328

open OMA.S_mo_468328
open scoped BigOperators

open Module

private theorem twiceZero {𝕜 V : Type*} [Field 𝕜] [CharZero 𝕜] [AddCommGroup V]
    [Module 𝕜 V] (v : V) (h : v + v = 0) : v = 0 := by
  have h' : (2 : 𝕜) • v = 0 := by simpa [two_smul] using h
  exact (smul_eq_zero.mp h').resolve_left (by norm_num)

private def creationIndex {n : ℕ} (ι : Type*) :
    Sum (ι × (Fin n → Bool)) (ι × (Fin n → Bool)) ≃ ι × (Fin (n + 1) → Bool) where
  toFun := Sum.elim (fun p => (p.1, Fin.cons false p.2))
    (fun p => (p.1, Fin.cons true p.2))
  invFun p := if p.2 0 then .inr (p.1, Fin.tail p.2) else .inl (p.1, Fin.tail p.2)
  left_inv := by rintro (p | p) <;> simp
  right_inv := by
    rintro ⟨a, s⟩
    have hs := congrArg (fun t => (a, t)) (Fin.cons_self_tail s)
    cases h : s 0 <;> simpa only [h, Bool.false_eq_true, if_false, if_true, Sum.elim_inl,
      Sum.elim_inr] using hs

set_option maxHeartbeats 1500000 in
private theorem buildBasis {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (n : ℕ) :
    ∀ (V : Type*) [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (A B : Fin n → End 𝕜 V),
    (∀ i j v, A i (A j v) + A j (A i v) = 0) →
    (∀ i j v, B i (B j v) + B j (B i v) = 0) →
    (∀ i j v, A i (B j v) + B j (A i v) = if i = j then v else 0) →
    ∃ (m : ℕ) (vacuum : Fin m → V) (b : Basis (Fin m × (Fin n → Bool)) 𝕜 V),
      (∀ i j, A i (vacuum j) = 0) ∧ ∀ j s, b (j, s) = create B s (vacuum j) := by
  induction n with
  | zero =>
    intro V _ _ _ A B hA hB hAB
    let b := finBasis 𝕜 V
    refine ⟨_, b, b.reindex (Equiv.prodUnique _ _).symm, fun i => i.elim0, ?_⟩
    intro j s
    simp [Basis.reindex_apply, create]
  | succ n ih =>
    intro V _ _ _ A B hA hB hAB
    let K := LinearMap.ker (A 0)
    have ha (v : V) : A 0 (A 0 v) = 0 := twiceZero (𝕜 := 𝕜) _ (hA 0 0 v)
    have hb (v : V) : B 0 (B 0 v) = 0 := twiceZero (𝕜 := 𝕜) _ (hB 0 0 v)
    have hab (v : V) : A 0 (B 0 v) + B 0 (A 0 v) = v := by simpa using hAB 0 0 v
    let A' (i : Fin n) : End 𝕜 K := (A i.succ).restrict fun v hv => by
      change A 0 v = 0 at hv
      change A 0 (A i.succ v) = 0
      simpa [hv] using hA 0 i.succ v
    let B' (i : Fin n) : End 𝕜 K := (B i.succ).restrict fun v hv => by
      change A 0 v = 0 at hv
      change A 0 (B i.succ v) = 0
      simpa [hv, Ne.symm (Fin.succ_ne_zero i)] using hAB 0 i.succ v
    obtain ⟨m, w, b, hVac, hBasis⟩ := ih K A' B'
      (fun i j v => Subtype.ext (hA i.succ j.succ v))
      (fun i j v => Subtype.ext (hB i.succ j.succ v))
      (fun i j v => Subtype.ext (by
        change A i.succ (B j.succ v) + B j.succ (A i.succ v) = _
        split_ifs with hij
        · simpa [hij] using hAB i.succ j.succ v
        · simpa [hij] using hAB i.succ j.succ v))
    let e : (K × K) ≃ₗ[𝕜] V :=
      { toLinearMap := K.subtype.coprod ((B 0).comp K.subtype)
        invFun := fun v => (⟨A 0 (B 0 v), ha _⟩, ⟨A 0 v, ha _⟩)
        left_inv := by
          rintro ⟨x, y⟩
          have hx : A 0 (x : V) = 0 := x.property
          have hy : A 0 (y : V) = 0 := y.property
          have hbx : A 0 (B 0 (x : V)) = x := by simpa [hx] using hab x
          have hby : A 0 (B 0 (y : V)) = y := by simpa [hy] using hab y
          apply Prod.ext <;> apply Subtype.ext
          · change A 0 (B 0 ((x : V) + B 0 y)) = x
            simp [map_add, hb, hbx]
          · change A 0 ((x : V) + B 0 y) = y
            simp [map_add, hx, hby]
        right_inv := fun v => hab v }
    have hCreate : ∀ (k : ℕ) (D : Fin k → End 𝕜 K) (E : Fin k → End 𝕜 V),
        (∀ i v, ((D i v : K) : V) = E i v) →
        ∀ s v, ((create D s v : K) : V) = create E s (v : V) := by
      intro k
      induction k with
      | zero => intros; rfl
      | succ k ih' =>
        intro D E hDE s v
        have h := ih' (fun i => D i.succ) (fun i => E i.succ)
          (fun i w => hDE i.succ w) (fun i => s i.succ) v
        simp only [create]
        split
        · rw [hDE, h]
        · exact h
    refine ⟨m, fun j => w j, (b.prod b).map e |>.reindex (creationIndex _), ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · exact (w j).property
      · exact congrArg Subtype.val (hVac i j)
    · intro j s
      have h := congrArg Subtype.val (hBasis j (Fin.tail s))
      rw [hCreate n B' (fun i => B i.succ) (fun _ _ => rfl)] at h
      simp only [Basis.reindex_apply, Basis.map_apply, create]
      change e (b.prod b (if s 0 then Sum.inr (j, Fin.tail s) else Sum.inl (j, Fin.tail s))) = _
      split
      · rw [Basis.prod_apply]
        change (0 : V) + B 0 (b (j, Fin.tail s) : V) = _
        rw [zero_add, h]
        rfl
      · rw [Basis.prod_apply]
        change (b (j, Fin.tail s) : V) + B 0 0 = _
        rw [map_zero, add_zero]
        exact h

theorem OMA.solution : type_of% @OMA.S_mo_468328.main := by
  intro 𝕜 V _ _ _ _ n A hA hB hAB
  apply buildBasis n V A (fun i => (A i).adjoint)
  · intro i j v
    exact DFunLike.congr_fun (hA i j) v
  · intro i j v
    exact DFunLike.congr_fun (hB i j) v
  · intro i j v
    by_cases h : i = j <;> simpa [h] using DFunLike.congr_fun (hAB i j) v

import OMAStatements.S_mo_468328

namespace OMA.X_mo_468328

open Module OMA.S_mo_468328

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem create_natural [AddCommGroup W] [Module K W] (n : ℕ)
    (B : Fin n → End K V) (C : Fin n → End K W) (f : V → W)
    (h : ∀ i x, f (B i x) = C i (f x)) (s : Fin n → Bool) (v : V) :
    f (create B s v) = create C s (f v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht := ih (fun i : Fin n => B i.succ) (fun i : Fin n => C i.succ)
      (fun i => h i.succ) (fun i : Fin n => s i.succ)
    by_cases hs : s 0 = true <;> simp [create, hs, h, ht]

def kerDecompose (A B : End K V) (haa : ∀ x, A (A x) = 0) (hbb : ∀ x, B (B x) = 0)
    (hab : ∀ x, A (B x) + B (A x) = x) : (↥(LinearMap.ker A) × ↥(LinearMap.ker A)) ≃ₗ[K] V where
  toFun x := x.1.val + B x.2.val
  invFun x := (⟨A (B x), haa (B x)⟩, ⟨A x, haa x⟩)
  left_inv x := by
    have hfix (u : LinearMap.ker A) : A (B u.val) = u.val := by
      simpa only [LinearMap.mem_ker.mp u.prop, map_zero, add_zero] using hab u.val
    apply Prod.ext <;> apply Subtype.ext
    · change A (B (x.1.val + B x.2.val)) = x.1.val
      rw [map_add, hbb, add_zero, hfix]
    · change A (x.1.val + B x.2.val) = x.2.val
      rw [map_add, LinearMap.mem_ker.mp x.1.prop, zero_add, hfix]
  right_inv x := hab x
  map_add' x y := by
    change (x.1.val + y.1.val) + B (x.2.val + y.2.val) =
      (x.1.val + B x.2.val) + (y.1.val + B y.2.val)
    rw [map_add]
    abel
  map_smul' c x := by
    change c • x.1.val + B (c • x.2.val) = c • (x.1.val + B x.2.val)
    rw [map_smul, smul_add]

def splitIndex (m n : ℕ) :
    (Fin m × (Fin (n+1) → Bool)) ≃ ((Fin m × (Fin n → Bool)) ⊕ (Fin m × (Fin n → Bool))) where
  toFun x := if x.2 0 then Sum.inr (x.1, Fin.tail x.2) else Sum.inl (x.1, Fin.tail x.2)
  invFun
    | Sum.inl x => (x.1, Fin.cons false x.2)
    | Sum.inr x => (x.1, Fin.cons true x.2)
  left_inv x := by
    rcases x with ⟨j, s⟩
    cases h : s 0 <;> simpa [h] using congrArg (fun t => (j,t)) (Fin.cons_self_tail s)
  right_inv x := by cases x <;> simp

theorem algebraic [CharZero K] (n : ℕ) :
    ∀ (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (A B : Fin n → End K V),
    (∀ i j x, A i (A j x) + A j (A i x) = 0) →
    (∀ i j x, B i (B j x) + B j (B i x) = 0) →
    (∀ i j x, A i (B j x) + B j (A i x) = if i = j then x else 0) →
    ∃ (m : ℕ) (vacuum : Fin m → V) (b : Basis (Fin m × (Fin n → Bool)) K V),
      (∀ i j, A i (vacuum j) = 0) ∧
      ∀ j s, b (j, s) = create B s (vacuum j) := by
  classical
  induction n with
  | zero =>
    intro V _ _ _ A B haa hbb hab
    let m := finrank K V
    let b := Module.finBasis K V
    let e : (Fin m × (Fin 0 → Bool)) ≃ Fin m := Equiv.prodUnique _ _
    refine ⟨m, b, b.reindex e.symm, fun i _ => Fin.elim0 i, fun j s => ?_⟩
    rw [Basis.reindex_apply]
    rfl
  | succ n ih =>
    intro V _ _ _ A B haa hbb hab
    let E := LinearMap.ker (A 0)
    have hAA (x : V) : A 0 (A 0 x) = 0 := by
      have h := haa 0 0 x
      rw [← two_smul K] at h
      exact (smul_eq_zero.mp h).resolve_left two_ne_zero
    have hBB (x : V) : B 0 (B 0 x) = 0 := by
      have h := hbb 0 0 x
      rw [← two_smul K] at h
      exact (smul_eq_zero.mp h).resolve_left two_ne_zero
    have hAB (x : V) : A 0 (B 0 x) + B 0 (A 0 x) = x := by simpa using hab 0 0 x
    have ha (i : Fin n) (x : V) (hx : x ∈ E) : A i.succ x ∈ E := by
      change A 0 (A i.succ x) = 0
      have he : A 0 x = 0 := hx
      simpa only [he, map_zero, add_zero] using haa 0 i.succ x
    have hb (i : Fin n) (x : V) (hx : x ∈ E) : B i.succ x ∈ E := by
      change A 0 (B i.succ x) = 0
      have he : A 0 x = 0 := hx
      simpa only [he, map_zero, add_zero, if_neg (Fin.succ_ne_zero i).symm] using hab 0 i.succ x
    let a : Fin n → End K E := fun i => (A i.succ).restrict (ha i)
    let b : Fin n → End K E := fun i => (B i.succ).restrict (hb i)
    have haW (i j : Fin n) (x : E) : a i (a j x) + a j (a i x) = 0 :=
      Subtype.ext (haa i.succ j.succ x.val)
    have hbW (i j : Fin n) (x : E) : b i (b j x) + b j (b i x) = 0 :=
      Subtype.ext (hbb i.succ j.succ x.val)
    have habW (i j : Fin n) (x : E) : a i (b j x) + b j (a i x) = if i = j then x else 0 := by
      by_cases h : i = j
      · subst j
        rw [if_pos rfl]
        apply Subtype.ext
        change A i.succ (B i.succ x.val) + B i.succ (A i.succ x.val) = x.val
        simpa using hab i.succ i.succ x.val
      · rw [if_neg h]
        have hs : i.succ ≠ j.succ := fun he => h (Fin.succ_inj.mp he)
        apply Subtype.ext
        change A i.succ (B j.succ x.val) + B j.succ (A i.succ x.val) = 0
        simpa [hs] using hab i.succ j.succ x.val
    obtain ⟨m, u, bE, hz, hu⟩ := ih E a b haW hbW habW
    let decomp := kerDecompose (A 0) (B 0) hAA hBB hAB
    let bV := ((bE.prod bE).map decomp).reindex (splitIndex m n).symm
    refine ⟨m, fun j => (u j).val, bV, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · exact (u j).prop
      · exact congrArg Subtype.val (hz i j)
    · intro j s
      have hcreate := create_natural n b (fun i => B i.succ) (fun x : E => x.val)
        (fun _ _ => rfl) (Fin.tail s) (u j)
      change (((bE.prod bE).map decomp).reindex (splitIndex m n).symm) (j,s) =
        create B s (u j).val
      rw [Basis.reindex_apply, Basis.map_apply]
      rw [create]
      change decomp (bE.prod bE (splitIndex m n (j,s))) =
        if s 0 then B 0 (create (fun i : Fin n => B i.succ) (Fin.tail s) (u j).val)
        else create (fun i : Fin n => B i.succ) (Fin.tail s) (u j).val
      rw [← hcreate, ← hu j (Fin.tail s)]
      by_cases h : s 0 = true
      · simp [splitIndex, h, decomp, kerDecompose, Basis.prod_apply]
      · simp [splitIndex, h, decomp, kerDecompose, Basis.prod_apply]

end OMA.X_mo_468328

theorem OMA.solution : type_of% @OMA.S_mo_468328.main := by
  intro K V _ _ _ _ n A haa hbb hab
  apply OMA.X_mo_468328.algebraic n V A (fun i => (A i).adjoint)
  · intro i j x
    exact LinearMap.congr_fun (haa i j) x
  · intro i j x
    exact LinearMap.congr_fun (hbb i j) x
  · intro i j x
    by_cases h : i = j
    · rw [if_pos h]
      have he := hab i j
      rw [if_pos h] at he
      exact LinearMap.congr_fun he x
    · rw [if_neg h]
      have he := hab i j
      rw [if_neg h] at he
      exact LinearMap.congr_fun he x

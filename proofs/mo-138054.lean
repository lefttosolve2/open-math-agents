import OMAStatements.S_mo_138054

namespace OMA.P_mo_138054

open OMA.S_mo_138054

section LinearAlgebra

variable {k : Type} [Field k]

private theorem k_mul_inv_cancel {a : k} (ha : a ≠ 0) : a * a⁻¹ = 1 :=
  Field.mul_inv_cancel a ha

private theorem k_inv_mul_cancel {a : k} (ha : a ≠ 0) : a⁻¹ * a = 1 :=
  (mul_comm a⁻¹ a).trans (k_mul_inv_cancel ha)

private theorem k_one_ne_zero : (1 : k) ≠ 0 := by
  intro h
  rcases Nontrivial.exists_pair_ne (α := k) with ⟨x, y, hxy⟩
  apply hxy
  calc x = x * 1 := (mul_one x).symm
    _ = x * 0 := by rw [h]
    _ = 0 := mul_zero x
    _ = y * 0 := (mul_zero y).symm
    _ = y * 1 := by rw [h]
    _ = y := mul_one y

private theorem k_mul_right_cancel {a b c : k} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  calc a = a * (c * c⁻¹) := by rw [k_mul_inv_cancel hc, mul_one]
    _ = (a * c) * c⁻¹ := (mul_assoc a c c⁻¹).symm
    _ = (b * c) * c⁻¹ := by rw [h]
    _ = b * (c * c⁻¹) := mul_assoc b c c⁻¹
    _ = b := by rw [k_mul_inv_cancel hc, mul_one]

private theorem k_eq_of_add_neg_one_mul_zero {a b : k} (h : a + (-1 : k) * b = 0) : a = b := by
  have h1 : a + (-b) = 0 := by rwa [neg_one_mul] at h
  calc a = a + (-b + b) := by rw [neg_add_cancel, add_zero]
    _ = (a + -b) + b := (add_assoc a (-b) b).symm
    _ = 0 + b := by rw [h1]
    _ = b := zero_add b

private theorem vAdd_comm {d : Nat} (u v : Fin d → k) : vAdd u v = vAdd v u := by
  funext i; exact add_comm (u i) (v i)

private theorem vAdd_assoc {d : Nat} (u v w : Fin d → k) :
    vAdd (vAdd u v) w = vAdd u (vAdd v w) := by
  funext i; exact add_assoc (u i) (v i) (w i)

private theorem vZero_add {d : Nat} (v : Fin d → k) : vAdd vZero v = v := by
  funext i; exact zero_add (v i)

private theorem vAdd_zero {d : Nat} (v : Fin d → k) : vAdd v vZero = v := by
  funext i; exact add_zero (v i)

private theorem vSmul_zero {d : Nat} (c : k) : vSmul c (vZero (k := k) (d := d)) = vZero := by
  funext i; exact mul_zero c

private theorem zero_vSmul {d : Nat} (v : Fin d → k) : vSmul (0 : k) v = vZero := by
  funext i; exact zero_mul (v i)

private theorem one_vSmul {d : Nat} (v : Fin d → k) : vSmul (1 : k) v = v := by
  funext i; exact one_mul (v i)

private theorem vSmul_vSmul {d : Nat} (a b : k) (v : Fin d → k) :
    vSmul a (vSmul b v) = vSmul (a * b) v := by
  funext i; exact (mul_assoc a b (v i)).symm

private theorem vSmul_add {d : Nat} (c : k) (u v : Fin d → k) :
    vSmul c (vAdd u v) = vAdd (vSmul c u) (vSmul c v) := by
  funext i; exact mul_add c (u i) (v i)

private theorem add_vSmul {d : Nat} (a b : k) (v : Fin d → k) :
    vSmul (a + b) v = vAdd (vSmul a v) (vSmul b v) := by
  funext i; exact add_mul a b (v i)

private def vNeg {d : Nat} (v : Fin d → k) : Fin d → k :=
  vSmul (-1 : k) v

private theorem vAdd_vNeg {d : Nat} (v : Fin d → k) : vAdd v (vNeg v) = vZero := by
  funext i
  change v i + (-1 : k) * v i = 0
  rw [neg_one_mul, add_neg_cancel]

private theorem vNeg_add_cancel {d : Nat} (u v : Fin d → k) :
    vAdd (vAdd u v) (vNeg v) = u := by
  rw [vAdd_assoc, vAdd_vNeg, vAdd_zero]

private def stdBasis {d : Nat} (i : Fin d) : Fin d → k :=
  fun j => if j = i then 1 else 0

private def kFinSum : ∀ {n : Nat}, (Fin n → k) → k
  | 0, _ => 0
  | _ + 1, f => kFinSum (fun i => f i.castSucc) + f (Fin.last _)

private def vFinSum {d : Nat} : ∀ {n : Nat}, (Fin n → (Fin d → k)) → (Fin d → k)
  | 0, _ => vZero
  | _ + 1, f => vAdd (vFinSum (fun i => f i.castSucc)) (f (Fin.last _))

private theorem vFinSum_apply {d : Nat} : ∀ {n : Nat} (f : Fin n → (Fin d → k)) (j : Fin d),
    vFinSum f j = kFinSum (fun i => f i j)
  | 0, _, _ => rfl
  | _ + 1, f, j => by
    change vFinSum (fun i => f i.castSucc) j + f (Fin.last _) j = _
    rw [vFinSum_apply (fun i => f i.castSucc) j]
    rfl

private theorem kFinSum_zero : ∀ {n : Nat}, kFinSum (k := k) (fun _ : Fin n => 0) = 0
  | 0 => rfl
  | _ + 1 => by
    change kFinSum (fun _ => (0 : k)) + 0 = 0
    rw [kFinSum_zero, add_zero]

private theorem kFinSum_add : ∀ {n : Nat} (f g : Fin n → k),
    kFinSum (fun i => f i + g i) = kFinSum f + kFinSum g
  | 0, _, _ => (add_zero 0).symm
  | _ + 1, f, g => by
    change kFinSum (fun i => f i.castSucc + g i.castSucc) + (f (Fin.last _) + g (Fin.last _)) =
      (kFinSum (fun i => f i.castSucc) + f (Fin.last _)) + (kFinSum (fun i => g i.castSucc) + g (Fin.last _))
    rw [kFinSum_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [add_assoc, ← add_assoc (kFinSum (fun i => g i.castSucc)), add_comm (kFinSum (fun i => g i.castSucc)),
        add_assoc, ← add_assoc]

private theorem kFinSum_mul_left : ∀ {n : Nat} (c : k) (f : Fin n → k),
    kFinSum (fun i => c * f i) = c * kFinSum f
  | 0, c, _ => (mul_zero c).symm
  | _ + 1, c, f => by
    change kFinSum (fun i => c * f i.castSucc) + c * f (Fin.last _) =
      c * (kFinSum (fun i => f i.castSucc) + f (Fin.last _))
    rw [kFinSum_mul_left c (fun i => f i.castSucc), mul_add]

private theorem castSucc_ne_last {m : Nat} (j : Fin m) : j.castSucc ≠ Fin.last m :=
  fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h)

private theorem kFinSum_ite_eq : ∀ {n : Nat} (i : Fin n) (f : Fin n → k),
    kFinSum (fun j => if j = i then f j else 0) = f i
  | 0, i, _ => Fin.elim0 i
  | m + 1, i, f => by
    refine Fin.lastCases ?_ ?_ i
    · change kFinSum (fun j : Fin m => if j.castSucc = Fin.last m then f j.castSucc else 0) +
        (if Fin.last m = Fin.last m then f (Fin.last m) else 0) = f (Fin.last m)
      have h0 : (fun j : Fin m => if j.castSucc = Fin.last m then f j.castSucc else 0) = fun _ => 0 := by
        funext j; exact if_neg (castSucc_ne_last j)
      rw [h0, kFinSum_zero, zero_add, if_pos rfl]
    · intro j
      change kFinSum (fun t : Fin m => if t.castSucc = j.castSucc then f t.castSucc else 0) +
        (if Fin.last m = j.castSucc then f (Fin.last m) else 0) = f j.castSucc
      have h1 : (fun t : Fin m => if t.castSucc = j.castSucc then f t.castSucc else 0) =
          fun t : Fin m => if t = j then f t.castSucc else 0 := by
        funext t
        by_cases h : t = j
        · subst h; simp
        · have hne : t.castSucc ≠ j.castSucc := fun heq => h (Fin.castSucc_inj.mp heq)
          rw [if_neg hne, if_neg h]
      rw [h1, kFinSum_ite_eq j (fun t => f t.castSucc), if_neg (Ne.symm (castSucc_ne_last j)), add_zero]

private theorem kFinSum_const : ∀ {n : Nat} (c : k),
    kFinSum (fun _ : Fin n => c) = (n : k) * c
  | 0, c => by simp [kFinSum]
  | m + 1, c => by
    change kFinSum (fun _ : Fin m => c) + c = ((m + 1 : Nat) : k) * c
    rw [kFinSum_const c, Nat.cast_succ, add_mul, one_mul]

private theorem vFinSum_expand {d : Nat} (v : Fin d → k) :
    vFinSum (fun i : Fin d => vSmul (v i) (stdBasis i)) = v := by
  funext j
  rw [vFinSum_apply]
  have h : (fun i : Fin d => v i * stdBasis i j) = fun i : Fin d => if i = j then v i else 0 := by
    funext i
    dsimp [stdBasis]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (Ne.symm hij), if_neg hij, mul_zero]
  change kFinSum (fun i => v i * stdBasis i j) = v j; rw [h, kFinSum_ite_eq]

private theorem linear_map_vZero {m n : Nat} (f : (Fin m → k) → (Fin n → k))
    (hsmul : ∀ c v, f (vSmul c v) = vSmul c (f v)) : f vZero = vZero := by
  have h := hsmul 0 vZero
  rw [zero_vSmul, zero_vSmul] at h
  exact h

private theorem linear_map_vFinSum {m n : Nat} (f : (Fin m → k) → (Fin n → k))
    (hadd : ∀ u v, f (vAdd u v) = vAdd (f u) (f v))
    (hsmul : ∀ c v, f (vSmul c v) = vSmul c (f v)) :
    ∀ {r : Nat} (g : Fin r → (Fin m → k)),
      f (vFinSum g) = vFinSum (fun i => f (g i))
  | 0, _ => linear_map_vZero f hsmul
  | _ + 1, g => by
    change f (vAdd (vFinSum (fun i => g i.castSucc)) (g (Fin.last _))) =
      vAdd (vFinSum (fun i => f (g i.castSucc))) (f (g (Fin.last _)))
    rw [hadd, linear_map_vFinSum f hadd hsmul]

private theorem vFinSum_add {d : Nat} : ∀ {n : Nat} (f g : Fin n → (Fin d → k)),
    vFinSum (fun i => vAdd (f i) (g i)) = vAdd (vFinSum f) (vFinSum g)
  | 0, _, _ => (vAdd_zero vZero).symm
  | _ + 1, f, g => by
    funext j
    rw [vFinSum_apply, vAdd, vFinSum_apply, vFinSum_apply]
    exact kFinSum_add (fun i => f i j) (fun i => g i j)

private theorem vFinSum_smul {d : Nat} : ∀ {n : Nat} (c : k) (f : Fin n → (Fin d → k)),
    vFinSum (fun i => vSmul c (f i)) = vSmul c (vFinSum f)
  | 0, c, _ => (vSmul_zero c).symm
  | _ + 1, c, f => by
    funext j
    rw [vFinSum_apply, vSmul, vFinSum_apply]
    exact kFinSum_mul_left c (fun i => f i j)

private theorem kFinSum_perm {n : Nat} (σ : Equiv.Perm (Fin n)) (f : Fin n → k) :
    kFinSum (fun i => f (σ i)) = kFinSum f := by
  -- Prove by induction on n using swap with last
  induction n with
  | zero => rfl
  | succ m ih =>
    let j0 : Fin (m + 1) := σ.symm (Fin.last m)
    -- Construct a permutation τ of Fin m such that σ' := swap(j0, last) ∘ ...
    let e : Equiv.Perm (Fin (m + 1)) := Equiv.swap j0 (Fin.last m)
    let σ1 : Equiv.Perm (Fin (m + 1)) := σ * e
    have hlast : σ1 (Fin.last m) = Fin.last m := by
      change σ (Equiv.swap j0 (Fin.last m) (Fin.last m)) = Fin.last m
      rw [Equiv.swap_apply_right]
      exact σ.apply_symm_apply (Fin.last m)
    -- First show kFinSum (f ∘ σ) = kFinSum (f ∘ σ1) since e = swap j0 (last m)
    have hswap : ∀ (g : Fin (m + 1) → k) (a : Fin (m + 1)),
        kFinSum (fun i => g (Equiv.swap a (Fin.last m) i)) = kFinSum g := by
      intro g a
      refine Fin.lastCases ?_ ?_ a
      · simp
      · intro a0
        change kFinSum (fun i : Fin m => g (Equiv.swap a0.castSucc (Fin.last m) i.castSucc)) +
          g (Equiv.swap a0.castSucc (Fin.last m) (Fin.last m)) =
          kFinSum (fun i : Fin m => g i.castSucc) + g (Fin.last m)
        rw [Equiv.swap_apply_right]
        have hdiff : ∀ (u v : Fin m → k),
            (∀ i, i ≠ a0 → u i = v i) →
            kFinSum u + v a0 = kFinSum v + u a0 := by
          intro u v hne
          have hu : ∀ i : Fin m, u i = (if i = a0 then u a0 else 0) + (if i = a0 then 0 else u i) := by
            intro i; by_cases h : i = a0 <;> simp [h]
          have hv : ∀ i : Fin m, v i = (if i = a0 then v a0 else 0) + (if i = a0 then 0 else v i) := by
            intro i; by_cases h : i = a0 <;> simp [h]
          have h1 : kFinSum u = u a0 + kFinSum (fun i => if i = a0 then 0 else u i) := by
            conv_lhs => rw [show u = fun i => (if i = a0 then u a0 else 0) + (if i = a0 then 0 else u i) from funext hu]
            rw [kFinSum_add, kFinSum_ite_eq a0 (fun _ => u a0)]
          have h2 : kFinSum v = v a0 + kFinSum (fun i => if i = a0 then 0 else v i) := by
            conv_lhs => rw [show v = fun i => (if i = a0 then v a0 else 0) + (if i = a0 then 0 else v i) from funext hv]
            rw [kFinSum_add, kFinSum_ite_eq a0 (fun _ => v a0)]
          have hrest : (fun i => if i = a0 then 0 else u i) = fun i => if i = a0 then 0 else v i := by
            funext i; by_cases h : i = a0
            · simp [h]
            · simp [h, hne i h]
          rw [h1, h2, hrest]
          rw [add_assoc, add_comm (kFinSum (fun i => if i = a0 then 0 else v i)), ← add_assoc,
              add_comm (u a0) (v a0), add_assoc, add_comm (u a0), ← add_assoc]
        have hstep := hdiff
          (fun i : Fin m => g (Equiv.swap a0.castSucc (Fin.last m) i.castSucc))
          (fun i : Fin m => g i.castSucc)
          (fun i hi => by
            rw [Equiv.swap_apply_of_ne_of_ne (fun h => hi (Fin.castSucc_inj.mp h)) (castSucc_ne_last i)])
        rw [Equiv.swap_apply_left] at hstep
        exact hstep
    have h1 : kFinSum (fun i => f (σ i)) = kFinSum (fun i => f (σ1 i)) :=
      (hswap (fun i => f (σ i)) j0).symm
    rw [h1]
    -- Restrict σ1 to Fin m
    have hcast : ∀ i : Fin m, (σ1 i.castSucc).val < m := by
      intro i
      have hne : σ1 i.castSucc ≠ Fin.last m := by
        intro heq
        have : i.castSucc = Fin.last m := σ1.injective (heq.trans hlast.symm)
        exact castSucc_ne_last i this
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (σ1 i.castSucc).isLt) (fun h => hne (Fin.ext h))
    have hcast_inv : ∀ i : Fin m, (σ1.symm i.castSucc).val < m := by
      intro i
      have hne : σ1.symm i.castSucc ≠ Fin.last m := by
        intro heq
        have : i.castSucc = σ1 (Fin.last m) := (σ1.apply_symm_apply _).symm.trans (congrArg σ1 heq)
        rw [hlast] at this
        exact castSucc_ne_last i this
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (σ1.symm i.castSucc).isLt) (fun h => hne (Fin.ext h))
    let τ : Equiv.Perm (Fin m) := {
      toFun := fun i => ⟨(σ1 i.castSucc).val, hcast i⟩
      invFun := fun i => ⟨(σ1.symm i.castSucc).val, hcast_inv i⟩
      left_inv := fun i => by
        apply Fin.ext
        change (σ1.symm (σ1 i.castSucc)).val = i.val
        rw [σ1.symm_apply_apply]; rfl
      right_inv := fun i => by
        apply Fin.ext
        change (σ1 (σ1.symm i.castSucc)).val = i.val
        rw [σ1.apply_symm_apply]; rfl
    }
    change kFinSum (fun i : Fin m => f (σ1 i.castSucc)) + f (σ1 (Fin.last m)) =
      kFinSum (fun i : Fin m => f i.castSucc) + f (Fin.last m)
    rw [hlast]
    congr 1
    have hfn : (fun i : Fin m => f (σ1 i.castSucc)) = fun i : Fin m => f (τ i).castSucc := by
      funext i; rfl
    rw [hfn]
    exact ih τ (fun i => f i.castSucc)

private theorem vFinSum_perm {d n : Nat} (σ : Equiv.Perm (Fin n)) (f : Fin n → (Fin d → k)) :
    vFinSum (fun i => f (σ i)) = vFinSum f := by
  funext j
  rw [vFinSum_apply, vFinSum_apply]
  exact kFinSum_perm σ (fun i => f i j)

/-- Existence of a linear projection onto any subspace of `Fin d -> k`. -/
private theorem exists_linear_proj : ∀ {d : Nat} (P : (Fin d → k) → Prop),
    P vZero →
    (∀ u v, P u → P v → P (vAdd u v)) →
    (∀ c v, P v → P (vSmul c v)) →
    ∃ π : (Fin d → k) → (Fin d → k),
      (∀ u v, π (vAdd u v) = vAdd (π u) (π v)) ∧
      (∀ c v, π (vSmul c v) = vSmul c (π v)) ∧
      (∀ v, P (π v)) ∧
      (∀ v, P v → π v = v)
  | 0, P, h0, _, _ =>
    ⟨fun _ => vZero, fun _ _ => (vAdd_zero vZero).symm, fun c _ => (vSmul_zero c).symm,
      fun _ => h0, fun v _ => funext fun i => Fin.elim0 i⟩
  | d + 1, P, h0, hadd, hsmul => by
    let extZero : (Fin d → k) → (Fin (d + 1) → k) :=
      fun u => Fin.lastCases 0 u
    let initV : (Fin (d + 1) → k) → (Fin d → k) :=
      fun v i => v i.castSucc
    have hext_add : ∀ u v, extZero (vAdd u v) = vAdd (extZero u) (extZero v) := by
      intro u v; funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [extZero, vAdd]
      · intro j; simp [extZero, vAdd]
    have hext_smul : ∀ c v, extZero (vSmul c v) = vSmul c (extZero v) := by
      intro c v; funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [extZero, vSmul]
      · intro j; simp [extZero, vSmul]
    have hext_zero : extZero (vZero (k := k) (d := d)) = vZero := by
      funext i; refine Fin.lastCases ?_ ?_ i <;> simp [extZero, vZero]
    let P' : (Fin d → k) → Prop := fun u => P (extZero u)
    have hP'0 : P' vZero := by dsimp [P']; rw [hext_zero]; exact h0
    have hP'add : ∀ u v, P' u → P' v → P' (vAdd u v) := fun u v hu hv => by
      dsimp [P']; rw [hext_add]; exact hadd _ _ hu hv
    have hP'smul : ∀ c v, P' v → P' (vSmul c v) := fun c v hv => by
      dsimp [P']; rw [hext_smul]; exact hsmul c _ hv
    rcases exists_linear_proj P' hP'0 hP'add hP'smul with ⟨π', hπ'add, hπ'smul, hπ'mem, hπ'fix⟩
    by_cases hlast : ∃ v0, P v0 ∧ v0 (Fin.last d) ≠ 0
    · rcases hlast with ⟨v0, hv0P, hv0ne⟩
      let e0 : Fin (d + 1) → k := vSmul (v0 (Fin.last d))⁻¹ v0
      have he0P : P e0 := hsmul _ _ hv0P
      have he0_last : e0 (Fin.last d) = 1 := k_inv_mul_cancel hv0ne
      let rem : (Fin (d + 1) → k) → (Fin d → k) :=
        fun v => initV (vAdd v (vNeg (vSmul (v (Fin.last d)) e0)))
      have hrem_eq : ∀ v, vAdd (vSmul (v (Fin.last d)) e0) (extZero (rem v)) = v := by
        intro v; funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [vAdd, vSmul, extZero, he0_last]
        · intro j
          simp only [vAdd, vSmul, extZero, Fin.lastCases_castSucc, rem, initV, vNeg]
          rw [neg_one_mul, add_comm (v j.castSucc), ← add_assoc, add_neg_cancel, zero_add]
      have hrem_add : ∀ u v, rem (vAdd u v) = vAdd (rem u) (rem v) := by
        intro u v; funext j
        change (u j.castSucc + v j.castSucc) + (-1) * ((u (Fin.last d) + v (Fin.last d)) * e0 j.castSucc) =
          (u j.castSucc + (-1) * (u (Fin.last d) * e0 j.castSucc)) +
          (v j.castSucc + (-1) * (v (Fin.last d) * e0 j.castSucc))
        rw [add_mul, mul_add, add_assoc, ← add_assoc (v j.castSucc), add_comm (v j.castSucc),
            add_assoc, ← add_assoc]
      have hrem_smul : ∀ c v, rem (vSmul c v) = vSmul c (rem v) := by
        intro c v; funext j
        change c * v j.castSucc + (-1) * (c * v (Fin.last d) * e0 j.castSucc) =
          c * (v j.castSucc + (-1) * (v (Fin.last d) * e0 j.castSucc))
        rw [mul_add, mul_assoc, ← mul_assoc (-1) c, mul_comm (-1) c, mul_assoc c (-1)]
      let π : (Fin (d + 1) → k) → (Fin (d + 1) → k) :=
        fun v => vAdd (vSmul (v (Fin.last d)) e0) (extZero (π' (rem v)))
      refine ⟨π, ?_, ?_, ?_, ?_⟩
      · intro u v
        dsimp [π]
        rw [hrem_add, hπ'add, hext_add]
        change vAdd (vSmul (u (Fin.last d) + v (Fin.last d)) e0) (vAdd (extZero (π' (rem u))) (extZero (π' (rem v)))) = _
        rw [add_vSmul, vAdd_assoc, ← vAdd_assoc (vSmul (v (Fin.last d)) e0),
            vAdd_comm (vSmul (v (Fin.last d)) e0), vAdd_assoc, ← vAdd_assoc]
      · intro c v
        dsimp [π]
        rw [hrem_smul, hπ'smul, hext_smul, vSmul_add]
        congr 1
        exact (vSmul_vSmul c (v (Fin.last d)) e0).symm
      · intro v
        exact hadd _ _ (hsmul _ _ he0P) (hπ'mem (rem v))
      · intro v hvP
        have hremP : P' (rem v) := by
          dsimp [P']
          have h1 : extZero (rem v) = vAdd v (vNeg (vSmul (v (Fin.last d)) e0)) := by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp [extZero, vAdd, vNeg, vSmul, he0_last]
            · intro j; simp [extZero, rem, initV]
          rw [h1]
          exact hadd _ _ hvP (hsmul _ _ (hsmul _ _ he0P))
        dsimp [π]
        rw [hπ'fix (rem v) hremP, hrem_eq v]
    · -- Every v ∈ P has v (Fin.last d) = 0
      let π : (Fin (d + 1) → k) → (Fin (d + 1) → k) := fun v => extZero (π' (initV v))
      refine ⟨π, ?_, ?_, ?_, ?_⟩
      · intro u v; dsimp [π]; rw [show initV (vAdd u v) = vAdd (initV u) (initV v) from rfl, hπ'add, hext_add]
      · intro c v; dsimp [π]; rw [show initV (vSmul c v) = vSmul c (initV v) from rfl, hπ'smul, hext_smul]
      · intro v; exact hπ'mem (initV v)
      · intro v hvP
        have hv0 : v (Fin.last d) = 0 := by
          by_contra hne
          exact hlast ⟨v, hvP, hne⟩
        have hv_eq : extZero (initV v) = v := by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [extZero, hv0]
          · intro j; simp [extZero, initV]
        have hmem : P' (initV v) := by dsimp [P']; rw [hv_eq]; exact hvP
        dsimp [π]; rw [hπ'fix (initV v) hmem, hv_eq]

/-- No injective linear map from `Fin m -> k` to `Fin n -> k` when `n < m`. -/
private theorem not_linear_injective_of_lt : ∀ {n m : Nat}, n < m →
    ∀ (f : (Fin m → k) → (Fin n → k)),
      (∀ u v, f (vAdd u v) = vAdd (f u) (f v)) →
      (∀ c v, f (vSmul c v) = vSmul c (f v)) →
      (∀ u v, f u = f v → u = v) → False
  | 0, m, hlt, f, _, hsmul, hinj => by
    have hm : 0 < m := hlt
    let e0 : Fin m → k := stdBasis ⟨0, hm⟩
    have hfe : f e0 = f vZero := funext fun i => Fin.elim0 i
    have he0 : e0 = vZero := hinj e0 vZero hfe
    have h1 : (1 : k) = 0 := by
      have := congrFun he0 ⟨0, hm⟩
      simpa [e0, stdBasis, vZero] using this
    exact k_one_ne_zero h1
  | n + 1, m, hlt, f, hadd, hsmul, hinj => by
    cases m with
    | zero => exact Nat.not_lt_zero _ hlt
    | succ m' =>
      have hlt' : n < m' := Nat.lt_of_succ_lt_succ hlt
      by_cases hex : ∃ v0 : Fin (m' + 1) → k, f v0 (Fin.last n) ≠ 0
      · rcases hex with ⟨v0, hv0ne⟩
        let e0 : Fin (m' + 1) → k := vSmul (f v0 (Fin.last n))⁻¹ v0
        have hfe0 : f e0 (Fin.last n) = 1 := by
          rw [hsmul]; exact k_inv_mul_cancel hv0ne
        -- Find a coordinate i0 where e0 i0 ≠ 0
        have hi0 : ∃ i0 : Fin (m' + 1), e0 i0 ≠ 0 := by
          by_contra hall
          have hz : e0 = vZero := funext fun i => by
            by_contra hne; exact hall ⟨i, hne⟩
          rw [hz, linear_map_vZero f hsmul] at hfe0
          exact k_one_ne_zero.symm hfe0
        rcases hi0 with ⟨i0, hi0ne⟩
        -- Map Fin m' -> k into ker(last ∘ f) via insertZero at i0, then subtract multiple of e0
        -- Simpler: use Equiv.swap i0 (Fin.last m') to put i0 at Fin.last m'!
        let sw : Equiv.Perm (Fin (m' + 1)) := Equiv.swap i0 (Fin.last m')
        let insSw : (Fin m' → k) → (Fin (m' + 1) → k) :=
          fun u j => Fin.lastCases (0 : k) u (sw j)
        let g : (Fin m' → k) → (Fin n → k) :=
          fun u j => f (vAdd (insSw u) (vNeg (vSmul (f (insSw u) (Fin.last n)) e0))) j.castSucc
        have hins_add : ∀ u v, insSw (vAdd u v) = vAdd (insSw u) (insSw v) := by
          intro u v; funext j; dsimp [insSw, vAdd]
          generalize sw j = t
          refine Fin.lastCases ?_ ?_ t <;> simp [vAdd]
        have hins_smul : ∀ c u, insSw (vSmul c u) = vSmul c (insSw u) := by
          intro c u; funext j; dsimp [insSw, vSmul]
          generalize sw j = t
          refine Fin.lastCases ?_ ?_ t <;> simp [vSmul]
        have hg_add : ∀ u v, g (vAdd u v) = vAdd (g u) (g v) := by
          intro u v; funext j
          simp only [g, vNeg, hins_add, hadd, hsmul, vAdd, vSmul]
          rw [add_mul, mul_add, add_assoc, ← add_assoc (f (insSw v) j.castSucc),
              add_comm (f (insSw v) j.castSucc), add_assoc, ← add_assoc]
        have hg_smul : ∀ c u, g (vSmul c u) = vSmul c (g u) := by
          intro c u; funext j
          simp only [g, vNeg, hins_smul, hadd, hsmul, vAdd, vSmul]
          rw [mul_add, mul_assoc, ← mul_assoc (-1) c, mul_comm (-1) c, mul_assoc c (-1)]
        have hg_inj : ∀ u v, g u = g v → u = v := by
          intro u v huv
          -- Let w = insSw u - c_u e0, w' = insSw v - c_v e0
          let wu := vAdd (insSw u) (vNeg (vSmul (f (insSw u) (Fin.last n)) e0))
          let wv := vAdd (insSw v) (vNeg (vSmul (f (insSw v) (Fin.last n)) e0))
          have hlast_zero : ∀ w, f (vAdd w (vNeg (vSmul (f w (Fin.last n)) e0))) (Fin.last n) = 0 := by
            intro w
            dsimp [vNeg]
            rw [hadd, hsmul, hsmul]
            change f w (Fin.last n) + (-1) * (f w (Fin.last n) * f e0 (Fin.last n)) = 0
            rw [hfe0, mul_one, neg_one_mul, add_neg_cancel]
          have hfeq : f wu = f wv := by
            funext j
            refine Fin.lastCases ?_ ?_ j
            · rw [hlast_zero, hlast_zero]
            · intro j'; exact congrFun huv j'
          have hweq : wu = wv := hinj wu wv hfeq
          -- Evaluate at i0: insSw u i0 = 0, insSw v i0 = 0
          have hci0 : f (insSw u) (Fin.last n) = f (insSw v) (Fin.last n) := by
            have hval := congrFun hweq i0
            have hsw0 : sw i0 = Fin.last m' := Equiv.swap_apply_left i0 (Fin.last m')
            have hu0 : insSw u i0 = 0 := by dsimp [insSw]; rw [hsw0, Fin.lastCases_last]
            have hv0' : insSw v i0 = 0 := by dsimp [insSw]; rw [hsw0, Fin.lastCases_last]
            change insSw u i0 + (-1) * (f (insSw u) (Fin.last n) * e0 i0) =
                   insSw v i0 + (-1) * (f (insSw v) (Fin.last n) * e0 i0) at hval
            rw [hu0, hv0', zero_add, zero_add, neg_one_mul, neg_one_mul] at hval
            have hmul := neg_inj.mp hval
            exact k_mul_right_cancel hi0ne hmul
          have hins_eq : insSw u = insSw v := by
            have := congrArg (fun z => vAdd z (vSmul (f (insSw u) (Fin.last n)) e0)) hweq
            dsimp [wu, wv] at this
            rw [← hci0] at this
            have hcancel : ∀ a b : Fin (m' + 1) → k, vAdd (vAdd a (vNeg b)) b = a := by
              intro a b; rw [vAdd_assoc, vAdd_comm (vNeg b), vAdd_vNeg, vAdd_zero]
            rw [hcancel, hcancel] at this
            exact this
          funext j
          have hval := congrFun hins_eq (sw.symm j.castSucc)
          dsimp [insSw] at hval
          rw [sw.apply_symm_apply] at hval
          simpa using hval
        exact not_linear_injective_of_lt hlt' g hg_add hg_smul hg_inj
      · -- Every v has f v (Fin.last n) = 0, so restrict f to Fin n
        let g : (Fin (m' + 1) → k) → (Fin n → k) := fun v j => f v j.castSucc
        have hg_inj : ∀ u v, g u = g v → u = v := by
          intro u v huv
          apply hinj
          funext j
          refine Fin.lastCases ?_ ?_ j
          · have hu : f u (Fin.last n) = 0 := by by_contra hne; exact hex ⟨u, hne⟩
            have hv : f v (Fin.last n) = 0 := by by_contra hne; exact hex ⟨v, hne⟩
            rw [hu, hv]
          · intro j'; exact congrFun huv j'
        exact not_linear_injective_of_lt (Nat.lt_trans hlt' (Nat.lt_succ_self m')) g
          (fun u v => funext fun j => congrFun (hadd u v) j.castSucc)
          (fun c v => funext fun j => congrFun (hsmul c v) j.castSucc)
          hg_inj

/-- An injective linear endomorphism of `Fin d -> k` is surjective. -/
private theorem linear_surjective_of_injective {d : Nat}
    (f : (Fin d → k) → (Fin d → k))
    (hadd : ∀ u v, f (vAdd u v) = vAdd (f u) (f v))
    (hsmul : ∀ c v, f (vSmul c v) = vSmul c (f v))
    (hinj : ∀ u v, f u = f v → u = v) :
    ∀ y : Fin d → k, ∃ x : Fin d → k, f x = y := by
  intro y
  by_contra hnot
  -- Define g : (Fin (d + 1) -> k) -> (Fin d -> k) by g(u, c) = f(u) + c • y, which is injective!
  let g : (Fin (d + 1) → k) → (Fin d → k) :=
    fun w => vAdd (f (fun i => w i.castSucc)) (vSmul (w (Fin.last d)) y)
  have hg_add : ∀ u v, g (vAdd u v) = vAdd (g u) (g v) := by
    intro u v; dsimp [g]
    change vAdd (f (vAdd (fun i => u i.castSucc) (fun i => v i.castSucc)))
      (vSmul (u (Fin.last d) + v (Fin.last d)) y) = _
    rw [hadd, add_vSmul, vAdd_assoc, ← vAdd_assoc (f (fun i => v i.castSucc)),
        vAdd_comm (f (fun i => v i.castSucc)), vAdd_assoc, ← vAdd_assoc]
  have hg_smul : ∀ c w, g (vSmul c w) = vSmul c (g w) := by
    intro c w; dsimp [g]
    change vAdd (f (vSmul c (fun i => w i.castSucc))) (vSmul (c * w (Fin.last d)) y) = _
    rw [hsmul, ← vSmul_vSmul, vSmul_add]
  have hg_inj : ∀ u v, g u = g v → u = v := by
    intro u v huv
    let du : Fin d → k := fun i => u i.castSucc + (-1) * v i.castSucc
    let dc : k := u (Fin.last d) + (-1) * v (Fin.last d)
    have hdiff : vAdd (f du) (vSmul dc y) = vZero := by
      have h1 : g (vAdd u (vNeg v)) = vZero := by
        dsimp [vNeg]; rw [hg_add, hg_smul, huv]
        exact vAdd_vNeg (g v)
      exact h1
    have hdc : dc = 0 := by
      by_contra hne
      apply hnot
      refine ⟨vSmul (-dc⁻¹) du, ?_⟩
      rw [hsmul]
      funext i
      have hi := congrFun hdiff i
      change f du i + dc * y i = 0 at hi
      have h2 : dc * y i = -(f du i) := eq_neg_of_add_eq_zero_right hi
      calc (-dc⁻¹) * f du i = dc⁻¹ * -(f du i) := by rw [neg_mul, mul_neg]
        _ = dc⁻¹ * (dc * y i) := by rw [h2]
        _ = (dc⁻¹ * dc) * y i := (mul_assoc _ _ _).symm
        _ = y i := by rw [k_inv_mul_cancel hne, one_mul]
    have hclast : u (Fin.last d) = v (Fin.last d) := by
      exact k_eq_of_add_neg_one_mul_zero hdc
    rw [hdc, zero_vSmul, vAdd_zero] at hdiff
    have hdu0 : du = vZero := hinj du vZero (hdiff.trans (linear_map_vZero f hsmul).symm)
    funext i
    refine Fin.lastCases hclast ?_ i
    intro j
    have hj := congrFun hdu0 j
    exact k_eq_of_add_neg_one_mul_zero hj
  exact not_linear_injective_of_lt (Nat.lt_succ_self d) g hg_add hg_smul hg_inj

end LinearAlgebra

section FinBijections

private def finProdEquiv (a b : Nat) : Fin (a * b) ≃ Fin a × Fin b where
  toFun x :=
    have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by subst h; simp at x; exact Fin.elim0 x)
    (⟨x.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ x.isLt)⟩,
     ⟨x.val % b, Nat.mod_lt x.val hb⟩)
  invFun p :=
    ⟨p.1.val * b + p.2.val, by
      have h1 : p.1.val + 1 ≤ a := p.1.isLt
      have h2 : p.1.val * b + b ≤ a * b := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right b h1
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left p.2.isLt _) h2⟩
  left_inv x := by
    apply Fin.ext
    dsimp
    have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by subst h; simp at x; exact Fin.elim0 x)
    rw [Nat.mul_comm (x.val / b) b]
    exact Nat.div_add_mod x.val b
  right_inv p := by
    rcases p with ⟨i, j⟩
    have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    apply Prod.ext
    · apply Fin.ext
      dsimp
      rw [Nat.mul_comm i.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    · apply Fin.ext
      dsimp
      rw [Nat.mul_comm i.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

private def finAddEquiv (a b : Nat) : Fin (a + b) ≃ Sum (Fin a) (Fin b) where
  toFun x :=
    if h : x.val < a then Sum.inl ⟨x.val, h⟩
    else Sum.inr ⟨x.val - a, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) x.isLt⟩
  invFun s :=
    match s with
    | Sum.inl i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩
    | Sum.inr j => ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩
  left_inv x := by
    apply Fin.ext
    by_cases h : x.val < a
    · simp [h]
    · simp [h, Nat.add_sub_of_le (Nat.le_of_not_lt h)]
  right_inv s := by
    cases s with
    | inl i =>
      dsimp
      rw [dif_pos i.isLt]
    | inr j =>
      dsimp
      have hge : ¬ (a + j.val < a) := Nat.not_lt.mpr (Nat.le_add_right a j.val)
      rw [dif_neg hge]
      congr 1; apply Fin.ext; exact Nat.add_sub_cancel_left a j.val

private def finPiEquiv : ∀ {r : Nat} (d : Fin r → Nat),
    Fin (natFinProd d) ≃ (∀ i : Fin r, Fin (d i))
  | 0, _ =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      left_inv := fun x => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x.isLt)).symm
      right_inv := fun f => funext fun i => Fin.elim0 i }
  | r + 1, d =>
    (finProdEquiv (natFinProd (fun i : Fin r => d i.castSucc)) (d (Fin.last r))).trans
      { toFun := fun p i =>
          Fin.lastCases p.2 (fun j => finPiEquiv (fun t : Fin r => d t.castSucc) p.1 j) i
        invFun := fun f =>
          ((finPiEquiv (fun t : Fin r => d t.castSucc)).symm (fun j => f j.castSucc), f (Fin.last r))
        left_inv := fun p => by
          rcases p with ⟨x, y⟩
          apply Prod.ext
          · dsimp
            have h : (fun j : Fin r => Fin.lastCases y (fun t => finPiEquiv (fun u => d u.castSucc) x t) j.castSucc) =
                finPiEquiv (fun t => d t.castSucc) x := by
              funext j; exact Fin.lastCases_castSucc j
            rw [h, Equiv.symm_apply_apply]
          · dsimp; exact Fin.lastCases_last
        right_inv := fun f => by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · dsimp; exact Fin.lastCases_last
          · intro j
            dsimp
            rw [Fin.lastCases_castSucc, Equiv.apply_symm_apply] }

private def finPowEquiv (d : Nat) : ∀ (n : Nat), Fin (d ^ n) ≃ (Fin n → Fin d)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      left_inv := fun x => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x.isLt)).symm
      right_inv := fun f => funext fun i => Fin.elim0 i }
  | n + 1 =>
    (finProdEquiv (d ^ n) d).trans
      { toFun := fun p i => Fin.lastCases p.2 (fun j => finPowEquiv d n p.1 j) i
        invFun := fun f => ((finPowEquiv d n).symm (fun j => f j.castSucc), f (Fin.last n))
        left_inv := fun p => by
          rcases p with ⟨x, y⟩
          apply Prod.ext
          · dsimp
            have h : (fun j : Fin n => Fin.lastCases y (fun t => finPowEquiv d n x t) j.castSucc) =
                finPowEquiv d n x := by
              funext j; exact Fin.lastCases_castSucc j
            rw [h, Equiv.symm_apply_apply]
          · dsimp; exact Fin.lastCases_last
        right_inv := fun f => by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · dsimp; exact Fin.lastCases_last
          · intro j; dsimp; rw [Fin.lastCases_castSucc, Equiv.apply_symm_apply] }

private def finSumEquiv : ∀ {r : Nat} (d : Fin r → Nat),
    Fin (natFinSum d) ≃ (Σ i : Fin r, Fin (d i))
  | 0, _ =>
    { toFun := fun x => Fin.elim0 x
      invFun := fun p => Fin.elim0 p.1
      left_inv := fun x => Fin.elim0 x
      right_inv := fun p => Fin.elim0 p.1 }
  | r + 1, d =>
    (finAddEquiv (natFinSum (fun i : Fin r => d i.castSucc)) (d (Fin.last r))).trans
      { toFun := fun s =>
          match s with
          | Sum.inl x =>
            let p := finSumEquiv (fun i : Fin r => d i.castSucc) x
            ⟨p.1.castSucc, p.2⟩
          | Sum.inr y => ⟨Fin.last r, y⟩
        invFun := fun p =>
          Fin.lastCases (motive := fun i => Fin (d i) → Sum (Fin (natFinSum (fun t : Fin r => d t.castSucc))) (Fin (d (Fin.last r))))
            (fun y => Sum.inr y)
            (fun j x => Sum.inl ((finSumEquiv (fun t : Fin r => d t.castSucc)).symm ⟨j, x⟩))
            p.1 p.2
        left_inv := fun s => by
          cases s with
          | inl x =>
            dsimp
            rw [Fin.lastCases_castSucc, Equiv.symm_apply_apply]
          | inr y =>
            dsimp
            rw [Fin.lastCases_last]
        right_inv := fun p => by
          rcases p with ⟨i, x⟩
          revert x
          refine Fin.lastCases (motive := fun i => ∀ x : Fin (d i),
            (match Fin.lastCases (motive := fun i => Fin (d i) → Sum (Fin (natFinSum (fun t : Fin r => d t.castSucc))) (Fin (d (Fin.last r))))
              (fun y => Sum.inr y)
              (fun j x => Sum.inl ((finSumEquiv (fun t : Fin r => d t.castSucc)).symm ⟨j, x⟩)) i x with
            | Sum.inl x0 =>
              let p0 := finSumEquiv (fun i : Fin r => d i.castSucc) x0
              ⟨p0.1.castSucc, p0.2⟩
            | Sum.inr y0 => ⟨Fin.last r, y0⟩) = (⟨i, x⟩ : Σ i : Fin (r + 1), Fin (d i))) ?_ ?_ i
          · intro y; simp
          · intro j y; simp only [Fin.lastCases_castSucc]; rw [Equiv.apply_symm_apply] }

private def liftPermLast {m : Nat} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases (Fin.last m) (fun j => (τ j).castSucc)
  invFun := Fin.lastCases (Fin.last m) (fun j => (τ.symm j).castSucc)
  left_inv := fun i => by
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv := fun i => by
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp

private def permEnum : ∀ (n : Nat), Fin (natFact n) ≃ Equiv.Perm (Fin n)
  | 0 =>
    { toFun := fun _ => 1
      invFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      left_inv := fun x => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x.isLt)).symm
      right_inv := fun σ => Equiv.ext fun i => Fin.elim0 i }
  | m + 1 =>
    (finProdEquiv (m + 1) (natFact m)).trans
      { toFun := fun p => Equiv.swap p.1 (Fin.last m) * liftPermLast (permEnum m p.2)
        invFun := fun σ =>
          let a := σ (Fin.last m)
          let σ1 : Equiv.Perm (Fin (m + 1)) := Equiv.swap a (Fin.last m) * σ
          have hlast : σ1 (Fin.last m) = Fin.last m := by
            change Equiv.swap a (Fin.last m) (σ (Fin.last m)) = Fin.last m
            exact Equiv.swap_apply_left a (Fin.last m)
          have hlt : ∀ i : Fin m, (σ1 i.castSucc).val < m := by
            intro i
            have hne : σ1 i.castSucc ≠ Fin.last m := fun heq =>
              castSucc_ne_last i (σ1.injective (heq.trans hlast.symm))
            exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (σ1 i.castSucc).isLt) (fun h => hne (Fin.ext h))
          have hlt_inv : ∀ i : Fin m, (σ1.symm i.castSucc).val < m := by
            intro i
            have hne : σ1.symm i.castSucc ≠ Fin.last m := fun heq => by
              have h1 : i.castSucc = σ1 (Fin.last m) := (σ1.apply_symm_apply _).symm.trans (congrArg σ1 heq)
              rw [hlast] at h1
              exact castSucc_ne_last i h1
            exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (σ1.symm i.castSucc).isLt) (fun h => hne (Fin.ext h))
          let τ : Equiv.Perm (Fin m) := {
            toFun := fun i => ⟨(σ1 i.castSucc).val, hlt i⟩
            invFun := fun i => ⟨(σ1.symm i.castSucc).val, hlt_inv i⟩
            left_inv := fun i => by apply Fin.ext; change (σ1.symm (σ1 i.castSucc)).val = i.val; rw [σ1.symm_apply_apply]; rfl
            right_inv := fun i => by apply Fin.ext; change (σ1 (σ1.symm i.castSucc)).val = i.val; rw [σ1.apply_symm_apply]; rfl
          }
          (a, (permEnum m).symm τ)
        left_inv := fun p => by
          rcases p with ⟨a, b⟩
          have ha : (Equiv.swap a (Fin.last m) * liftPermLast (permEnum m b)) (Fin.last m) = a := by
            change Equiv.swap a (Fin.last m) (liftPermLast (permEnum m b) (Fin.last m)) = a
            simp [liftPermLast]
          apply Prod.ext
          · exact ha
          · dsimp only
            suffices hteq : (⟨fun i => ⟨((Equiv.swap ((Equiv.swap a (Fin.last m) * liftPermLast (permEnum m b)) (Fin.last m)) (Fin.last m) *
                (Equiv.swap a (Fin.last m) * liftPermLast (permEnum m b))) i.castSucc).val, _⟩, _, _, _⟩ : Equiv.Perm (Fin m)) = permEnum m b by
              rw [hteq, Equiv.symm_apply_apply]
            apply Equiv.ext
            intro i
            apply Fin.ext
            change ((Equiv.swap ((Equiv.swap a (Fin.last m) * liftPermLast (permEnum m b)) (Fin.last m)) (Fin.last m) *
              (Equiv.swap a (Fin.last m) * liftPermLast (permEnum m b))) i.castSucc).val = (permEnum m b i).val
            rw [ha, ← mul_assoc, Equiv.swap_mul_self, one_mul]
            simp [liftPermLast]
        right_inv := fun σ => by
          dsimp only
          rw [Equiv.apply_symm_apply]
          apply Equiv.ext
          intro i
          let a := σ (Fin.last m)
          have h1 : Equiv.swap a (Fin.last m) * (Equiv.swap a (Fin.last m) * σ) = σ := by
            rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
          refine Fin.lastCases ?_ ?_ i
          · change Equiv.swap a (Fin.last m) (liftPermLast _ (Fin.last m)) = a
            simp [liftPermLast]
          · intro j
            change Equiv.swap a (Fin.last m) (liftPermLast _ j.castSucc) = σ j.castSucc
            simp only [liftPermLast, Equiv.coe_fn_mk, Fin.lastCases_castSucc]
            have heq : ∀ hlt, (⟨((Equiv.swap a (Fin.last m) * σ) j.castSucc).val, hlt⟩ : Fin m).castSucc =
                (Equiv.swap a (Fin.last m) * σ) j.castSucc := fun _ => Fin.ext rfl
            rw [heq]
            exact congrArg (fun f : Equiv.Perm (Fin (m + 1)) => f j.castSucc) h1 }

private def wreathEnum {G : Type} [Group G] {ordG : Nat} (eG : Fin ordG ≃ G) (n : Nat) :
    Fin (ordG ^ n * natFact n) ≃ WreathProd G n :=
  (finProdEquiv (ordG ^ n) (natFact n)).trans
    { toFun := fun p => ⟨fun i => eG (finPowEquiv ordG n p.1 i), permEnum n p.2⟩
      invFun := fun x => ((finPowEquiv ordG n).symm (fun i => eG.symm (x.vec i)), (permEnum n).symm x.perm)
      left_inv := fun p => by
        rcases p with ⟨a, b⟩
        apply Prod.ext
        · dsimp
          have h : (fun i => eG.symm (eG (finPowEquiv ordG n a i))) = finPowEquiv ordG n a := by
            funext i; exact eG.symm_apply_apply _
          rw [h, Equiv.symm_apply_apply]
        · exact Equiv.symm_apply_apply _ _
      right_inv := fun x => by
        cases x with | mk vx px =>
        dsimp
        congr 1
        · funext i; rw [Equiv.apply_symm_apply, eG.apply_symm_apply]
        · exact Equiv.apply_symm_apply _ _ }

end FinBijections

section RepToolkit

variable {k : Type} [Field k]

/-- Maschke's theorem + Schur's converse: if `dim R > 0` and every endomorphism is scalar, `R` is irreducible. -/
private theorem isIrrep_of_end_scalar {H : Type} [Group H] {ordH : Nat} (eH : Fin ordH ≃ H)
    (hchar : ∀ m : Nat, (m : k) = 0 → m = 0)
    (R : FinRep H k) (hdim : 0 < R.dim)
    (hschur : ∀ f : RepHom R R, ∃ c : k, ∀ v, f.toFun v = vSmul c v) :
    IsIrrep R := by
  refine ⟨hdim, ?_⟩
  intro P hP0 hPadd hPsmul hPact
  have hord_pos : 0 < ordH := Nat.pos_of_ne_zero (fun h0 => by
    have : Fin 0 := h0 ▸ eH.symm 1
    exact Fin.elim0 this)
  have hord_ne : (ordH : k) ≠ 0 := fun h0 => Nat.ne_of_gt hord_pos (hchar ordH h0)
  rcases exists_linear_proj P hP0 hPadd hPsmul with ⟨π, hπadd, hπsmul, hπmem, hπfix⟩
  -- Average π over H
  let avg : (Fin R.dim → k) → (Fin R.dim → k) :=
    fun v => vSmul (ordH : k)⁻¹ (vFinSum (fun t : Fin ordH => R.act (eH t) (π (R.act (eH t)⁻¹ v))))
  have havg_add : ∀ u v, avg (vAdd u v) = vAdd (avg u) (avg v) := by
    intro u v; dsimp [avg]
    have h1 : (fun t : Fin ordH => R.act (eH t) (π (R.act (eH t)⁻¹ (vAdd u v)))) =
        fun t => vAdd (R.act (eH t) (π (R.act (eH t)⁻¹ u))) (R.act (eH t) (π (R.act (eH t)⁻¹ v))) := by
      funext t; rw [R.act_add, hπadd, R.act_add]
    rw [h1, vFinSum_add, vSmul_add]
  have havg_smul : ∀ c v, avg (vSmul c v) = vSmul c (avg v) := by
    intro c v; dsimp [avg]
    have h1 : (fun t : Fin ordH => R.act (eH t) (π (R.act (eH t)⁻¹ (vSmul c v)))) =
        fun t => vSmul c (R.act (eH t) (π (R.act (eH t)⁻¹ v))) := by
      funext t; rw [R.act_smul, hπsmul, R.act_smul]
    rw [h1, vFinSum_smul, vSmul_vSmul, mul_comm (ordH : k)⁻¹ c, ← vSmul_vSmul]
  have havg_act : ∀ g v, avg (R.act g v) = R.act g (avg v) := by
    intro g v; dsimp [avg]
    rw [R.act_smul, linear_map_vFinSum (R.act g) (R.act_add g) (R.act_smul g)]
    congr 1
    let σ : Equiv.Perm (Fin ordH) := {
      toFun := fun t => eH.symm (g * eH t)
      invFun := fun t => eH.symm (g⁻¹ * eH t)
      left_inv := fun t => by simp
      right_inv := fun t => by simp
    }
    have hperm := vFinSum_perm σ (fun t : Fin ordH => R.act (eH t) (π (R.act (eH t)⁻¹ (R.act g v))))
    rw [← hperm]
    congr 1
    funext t
    dsimp [σ]
    rw [eH.apply_symm_apply, ← R.act_mul, mul_inv_rev, ← R.act_mul,
        mul_assoc, inv_mul_cancel, mul_one]
  let f : RepHom R R := ⟨avg, havg_add, havg_smul, havg_act⟩
  rcases hschur f with ⟨c, hc⟩
  have havg_mem : ∀ v, P (avg v) := by
    intro v; dsimp [avg]
    apply hPsmul
    have hsumP : ∀ {m : Nat} (g : Fin m → (Fin R.dim → k)), (∀ i, P (g i)) → P (vFinSum g) := by
      intro m; induction m with
      | zero => intro _ _; exact hP0
      | succ m' ih => intro g hg; exact hPadd _ _ (ih _ (fun i => hg i.castSucc)) (hg (Fin.last m'))
    exact hsumP _ (fun t => hPact _ _ (hπmem _))
  have havg_fix : ∀ v, P v → avg v = v := by
    intro v hvP; dsimp [avg]
    have hterm : (fun t : Fin ordH => R.act (eH t) (π (R.act (eH t)⁻¹ v))) = fun _ => v := by
      funext t
      rw [hπfix _ (hPact _ _ hvP), ← R.act_mul, mul_inv_cancel, R.act_one]
    rw [hterm]
    funext j
    rw [vSmul, vFinSum_apply, kFinSum_const, ← mul_assoc, k_inv_mul_cancel hord_ne, one_mul]
  -- Now c = 0 or c ≠ 0
  by_cases hc0 : c = 0
  · left
    intro v hvP
    have h1 := havg_fix v hvP
    have h2 : avg v = vZero := by change f.toFun v = vZero; rw [hc v, hc0, zero_vSmul]
    exact h1.symm.trans h2
  · right
    intro v
    have h1 : P (vSmul c v) := by rw [← hc v]; exact havg_mem v
    have h2 : P (vSmul c⁻¹ (vSmul c v)) := hPsmul c⁻¹ _ h1
    rw [vSmul_vSmul, k_inv_mul_cancel hc0, one_vSmul] at h2
    exact h2

private theorem rep_act_expand {G : Type} [Group G] (R : FinRep G k) (g : G)
    (w : Fin R.dim → k) (i : Fin R.dim) :
    R.act g w i = kFinSum (fun a : Fin R.dim => R.act g (stdBasis a) i * w a) := by
  have h1 : R.act g w = R.act g (vFinSum (fun a : Fin R.dim => vSmul (w a) (stdBasis a))) :=
    congrArg (R.act g) (vFinSum_expand w).symm
  rw [h1, linear_map_vFinSum (R.act g) (R.act_add g) (R.act_smul g), vFinSum_apply]
  congr 1; funext a
  rw [R.act_smul]
  exact mul_comm (w a) (R.act g (stdBasis a) i)

/-- Binary outer tensor product of representations of `G₁` and `G₂`. -/
private def tensorRep {G₁ G₂ : Type} [Group G₁] [Group G₂]
    (R : FinRep G₁ k) (S : FinRep G₂ k) : FinRep (G₁ × G₂) k where
  dim := R.dim * S.dim
  act g v :=
    fun idx =>
      let p := finProdEquiv R.dim S.dim idx
      kFinSum (fun i : Fin R.dim =>
        kFinSum (fun j : Fin S.dim =>
          R.act g.1 (stdBasis i) p.1 * S.act g.2 (stdBasis j) p.2 *
            v ((finProdEquiv R.dim S.dim).symm (i, j))))
  act_add g u v := by
    funext idx
    dsimp [vAdd]
    have h1 : ∀ i : Fin R.dim,
        kFinSum (fun j : Fin S.dim =>
          R.act g.1 (stdBasis i) (finProdEquiv R.dim S.dim idx).1 *
            S.act g.2 (stdBasis j) (finProdEquiv R.dim S.dim idx).2 *
            (u ((finProdEquiv R.dim S.dim).symm (i, j)) + v ((finProdEquiv R.dim S.dim).symm (i, j)))) =
        kFinSum (fun j : Fin S.dim =>
          R.act g.1 (stdBasis i) (finProdEquiv R.dim S.dim idx).1 *
            S.act g.2 (stdBasis j) (finProdEquiv R.dim S.dim idx).2 *
            u ((finProdEquiv R.dim S.dim).symm (i, j))) +
        kFinSum (fun j : Fin S.dim =>
          R.act g.1 (stdBasis i) (finProdEquiv R.dim S.dim idx).1 *
            S.act g.2 (stdBasis j) (finProdEquiv R.dim S.dim idx).2 *
            v ((finProdEquiv R.dim S.dim).symm (i, j))) := by
      intro i
      rw [← kFinSum_add]
      congr 1; funext j; exact mul_add _ _ _
    simp_rw [h1]
    exact kFinSum_add _ _
  act_smul g c v := by
    funext idx
    dsimp [vSmul]
    rw [← kFinSum_mul_left]
    congr 1; funext i
    rw [← kFinSum_mul_left]
    congr 1; funext j
    rw [mul_comm c, ← mul_assoc, mul_comm _ c, mul_assoc]
  act_one v := by
    funext idx
    have h1 : ∀ i : Fin R.dim,
        kFinSum (fun j : Fin S.dim =>
          R.act 1 (stdBasis i) (finProdEquiv R.dim S.dim idx).1 *
            S.act 1 (stdBasis j) (finProdEquiv R.dim S.dim idx).2 *
            v ((finProdEquiv R.dim S.dim).symm (i, j))) =
        if i = (finProdEquiv R.dim S.dim idx).1 then v idx else 0 := by
      intro i
      rw [R.act_one]
      have h2 : (fun j : Fin S.dim =>
          stdBasis i (finProdEquiv R.dim S.dim idx).1 *
            S.act 1 (stdBasis j) (finProdEquiv R.dim S.dim idx).2 *
            v ((finProdEquiv R.dim S.dim).symm (i, j))) =
          fun j : Fin S.dim =>
            if j = (finProdEquiv R.dim S.dim idx).2 then
              stdBasis i (finProdEquiv R.dim S.dim idx).1 * v ((finProdEquiv R.dim S.dim).symm (i, j))
            else 0 := by
        funext j
        rw [S.act_one]
        dsimp [stdBasis]
        by_cases hj : j = (finProdEquiv R.dim S.dim idx).2
        · subst hj; simp
        · rw [if_neg (Ne.symm hj), if_neg hj, mul_zero, zero_mul]
      rw [h2, kFinSum_ite_eq]
      dsimp [stdBasis]
      by_cases hi : i = (finProdEquiv R.dim S.dim idx).1
      · subst hi
        simp only [ite_true, one_mul, Prod.mk.eta, Equiv.symm_apply_apply]
      · rw [if_neg (Ne.symm hi), if_neg hi, zero_mul]
    have h1' : (fun i : Fin R.dim => kFinSum (fun j : Fin S.dim => R.act 1 (stdBasis i) (finProdEquiv R.dim S.dim idx).1 * S.act 1 (stdBasis j) (finProdEquiv R.dim S.dim idx).2 * v ((finProdEquiv R.dim S.dim).symm (i, j)))) = fun i => if i = (finProdEquiv R.dim S.dim idx).1 then v idx else 0 := funext h1
    dsimp only [Prod.fst_one, Prod.snd_one]
    rw [h1']
    exact kFinSum_ite_eq (finProdEquiv R.dim S.dim idx).1 (fun _ => v idx)
  act_mul g h v := by
    funext idx
    rcases g with ⟨g1, g2⟩
    rcases h with ⟨h1, h2⟩
    -- Expand R.act (g1 * h1) (stdBasis i) p.1 and S.act (g2 * h2) (stdBasis j) p.2
    have hR : ∀ i a, R.act (g1 * h1) (stdBasis i) a =
        kFinSum (fun i' : Fin R.dim => R.act g1 (stdBasis i') a * R.act h1 (stdBasis i) i') :=
      fun i a => by rw [R.act_mul]; exact rep_act_expand R g1 (R.act h1 (stdBasis i)) a
    have hS : ∀ j b, S.act (g2 * h2) (stdBasis j) b =
        kFinSum (fun j' : Fin S.dim => S.act g2 (stdBasis j') b * S.act h2 (stdBasis j) j') :=
      fun j b => by rw [S.act_mul]; exact rep_act_expand S g2 (S.act h2 (stdBasis j)) b
    have hswap : ∀ {m1 m2 : Nat} (F : Fin m1 → Fin m2 → k),
        kFinSum (fun x => kFinSum (fun y => F x y)) = kFinSum (fun y => kFinSum (fun x => F x y)) := by
      intro m1; induction m1 with
      | zero => intro _ _; exact kFinSum_zero.symm
      | succ m1' ih =>
        intro m2 F
        change kFinSum (fun x : Fin m1' => kFinSum (fun y => F x.castSucc y)) + kFinSum (fun y => F (Fin.last m1') y) =
          kFinSum (fun y => kFinSum (fun x : Fin m1' => F x.castSucc y) + F (Fin.last m1') y)
        rw [ih (fun x y => F x.castSucc y), kFinSum_add]
    dsimp only [Prod.fst_mul, Prod.snd_mul]
    set a := (finProdEquiv R.dim S.dim idx).1
    set b := (finProdEquiv R.dim S.dim idx).2
    -- Rewrite RHS by pushing products inside the sums and swapping summation order
    have hRHS : kFinSum (fun i' : Fin R.dim =>
          kFinSum (fun j' : Fin S.dim =>
            R.act g1 (stdBasis i') a * S.act g2 (stdBasis j') b *
              kFinSum (fun i : Fin R.dim =>
                kFinSum (fun j : Fin S.dim =>
                  R.act h1 (stdBasis i) i' * S.act h2 (stdBasis j) j' *
                    v ((finProdEquiv R.dim S.dim).symm (i, j)))))) =
        kFinSum (fun i : Fin R.dim =>
          kFinSum (fun j : Fin S.dim =>
            kFinSum (fun i' : Fin R.dim => R.act g1 (stdBasis i') a * R.act h1 (stdBasis i) i') *
            kFinSum (fun j' : Fin S.dim => S.act g2 (stdBasis j') b * S.act h2 (stdBasis j) j') *
              v ((finProdEquiv R.dim S.dim).symm (i, j)))) := by
      have hstep1 : ∀ i' j',
          R.act g1 (stdBasis i') a * S.act g2 (stdBasis j') b *
            kFinSum (fun i : Fin R.dim =>
              kFinSum (fun j : Fin S.dim =>
                R.act h1 (stdBasis i) i' * S.act h2 (stdBasis j) j' *
                  v ((finProdEquiv R.dim S.dim).symm (i, j)))) =
          kFinSum (fun i : Fin R.dim =>
            kFinSum (fun j : Fin S.dim =>
              (R.act g1 (stdBasis i') a * R.act h1 (stdBasis i) i') *
              (S.act g2 (stdBasis j') b * S.act h2 (stdBasis j) j') *
                v ((finProdEquiv R.dim S.dim).symm (i, j)))) := by
        intro i' j'
        rw [← kFinSum_mul_left]
        congr 1; funext i
        rw [← kFinSum_mul_left]
        congr 1; funext j
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
        congr 1
        rw [mul_assoc (R.act g1 (stdBasis i') a), mul_comm (S.act g2 (stdBasis j') b) (R.act h1 (stdBasis i) i'),
            ← mul_assoc (R.act g1 (stdBasis i') a)]
      simp_rw [hstep1]
      -- Swap (i', j') with (i, j)
      conv_lhs =>
        arg 1; ext i'
        rw [hswap]
      rw [hswap]
      congr 1; funext i
      conv_lhs =>
        arg 1; ext i'
        rw [hswap]
      rw [hswap]
      congr 1; funext j
      -- Factor out the product of sums
      have hmul_right : ∀ {m : Nat} (f : Fin m → k) (c : k),
          kFinSum (fun t => f t * c) = kFinSum f * c := by
        intro m f c
        calc kFinSum (fun t => f t * c) = kFinSum (fun t => c * f t) := by congr 1; funext t; exact mul_comm _ _
          _ = c * kFinSum f := kFinSum_mul_left c f
          _ = kFinSum f * c := mul_comm _ _
      simp_rw [hmul_right]
      have hfac : ∀ i',
          kFinSum (fun j' : Fin S.dim =>
            R.act g1 (stdBasis i') a * R.act h1 (stdBasis i) i' *
              (S.act g2 (stdBasis j') b * S.act h2 (stdBasis j) j')) =
          (R.act g1 (stdBasis i') a * R.act h1 (stdBasis i) i') *
            kFinSum (fun j' : Fin S.dim => S.act g2 (stdBasis j') b * S.act h2 (stdBasis j) j') :=
        fun i' => kFinSum_mul_left _ _
      simp_rw [hfac, hmul_right]
    simp_rw [Equiv.apply_symm_apply]
    rw [hRHS]
    congr 1; funext i; congr 1; funext j
    rw [hR i a, hS j b]

/-- Binary tensor Schur lemma (zero case): if `Hom(R₁, R₂) = 0`, then `Hom(R₁ ⊗ S₁, R₂ ⊗ S₂) = 0`. -/
private theorem tensorRep_hom_zero_left {G₁ G₂ : Type} [Group G₁] [Group G₂]
    (R₁ R₂ : FinRep G₁ k) (S₁ S₂ : FinRep G₂ k)
    (hzero : ∀ f : RepHom R₁ R₂, ∀ v, f.toFun v = vZero)
    (F : RepHom (tensorRep R₁ S₁) (tensorRep R₂ S₂)) :
    ∀ v, F.toFun v = vZero := by
  intro v
  funext idx
  set i2 := (finProdEquiv R₂.dim S₂.dim idx).1
  set j2 := (finProdEquiv R₂.dim S₂.dim idx).2
  -- For each j1 : Fin S₁.dim, slice F at (j1, j2) to get a G₁-homomorphism R₁ -> R₂
  have hslice : ∀ (j1 : Fin S₁.dim) (j2' : Fin S₂.dim),
      ∀ u : Fin R₁.dim → k,
        F.toFun (fun t => if (finProdEquiv R₁.dim S₁.dim t).2 = j1 then u (finProdEquiv R₁.dim S₁.dim t).1 else 0)
          ((finProdEquiv R₂.dim S₂.dim).symm (i2, j2')) = 0 := by
    intro j1 j2' u
    let emb : (Fin R₁.dim → k) → (Fin (tensorRep R₁ S₁).dim → k) :=
      fun w t => if (finProdEquiv R₁.dim S₁.dim t).2 = j1 then w (finProdEquiv R₁.dim S₁.dim t).1 else 0
    let f : RepHom R₁ R₂ := {
      toFun := fun w i => F.toFun (emb w) ((finProdEquiv R₂.dim S₂.dim).symm (i, j2'))
      map_add := fun u1 u2 => by
        funext i
        have he : emb (vAdd u1 u2) = vAdd (emb u1) (emb u2) := by
          funext t; dsimp [emb, vAdd]; split <;> simp
        rw [he, F.map_add]; rfl
      map_smul := fun c w => by
        funext i
        have he : emb (vSmul c w) = vSmul c (emb w) := by
          funext t; dsimp [emb, vSmul]; split <;> simp
        rw [he, F.map_smul]; rfl
      map_act := fun g w => by
        funext i
        have he : emb (R₁.act g w) = (tensorRep R₁ S₁).act (g, 1) (emb w) := by
          funext t
          dsimp [tensorRep, emb]
          have hS1 : ∀ j : Fin S₁.dim, S₁.act 1 (stdBasis j) (finProdEquiv R₁.dim S₁.dim t).2 =
              if j = (finProdEquiv R₁.dim S₁.dim t).2 then 1 else 0 := by
            intro j; rw [S₁.act_one]; dsimp [stdBasis]
            by_cases hj : j = (finProdEquiv R₁.dim S₁.dim t).2
            · subst hj; simp
            · rw [if_neg (Ne.symm hj), if_neg hj]
          have hinner : ∀ a : Fin R₁.dim,
              kFinSum (fun j : Fin S₁.dim =>
                R₁.act g (stdBasis a) (finProdEquiv R₁.dim S₁.dim t).1 *
                  S₁.act 1 (stdBasis j) (finProdEquiv R₁.dim S₁.dim t).2 *
                  (if (finProdEquiv R₁.dim S₁.dim ((finProdEquiv R₁.dim S₁.dim).symm (a, j))).2 = j1 then
                    w (finProdEquiv R₁.dim S₁.dim ((finProdEquiv R₁.dim S₁.dim).symm (a, j))).1 else 0)) =
              if (finProdEquiv R₁.dim S₁.dim t).2 = j1 then
                R₁.act g (stdBasis a) (finProdEquiv R₁.dim S₁.dim t).1 * w a
              else 0 := by
            intro a
            have hfn : (fun j : Fin S₁.dim =>
                R₁.act g (stdBasis a) (finProdEquiv R₁.dim S₁.dim t).1 *
                  S₁.act 1 (stdBasis j) (finProdEquiv R₁.dim S₁.dim t).2 *
                  (if (finProdEquiv R₁.dim S₁.dim ((finProdEquiv R₁.dim S₁.dim).symm (a, j))).2 = j1 then
                    w (finProdEquiv R₁.dim S₁.dim ((finProdEquiv R₁.dim S₁.dim).symm (a, j))).1 else 0)) =
                fun j : Fin S₁.dim =>
                  if j = (finProdEquiv R₁.dim S₁.dim t).2 then
                    if j = j1 then R₁.act g (stdBasis a) (finProdEquiv R₁.dim S₁.dim t).1 * w a else 0
                  else 0 := by
              funext j
              rw [hS1 j, Equiv.apply_symm_apply]
              by_cases hj : j = (finProdEquiv R₁.dim S₁.dim t).2
              · rw [if_pos hj, if_pos hj, mul_one]
                by_cases hj1 : j = j1 <;> simp [hj1]
              · rw [if_neg hj, if_neg hj, mul_zero, zero_mul]
            rw [hfn, kFinSum_ite_eq]
          simp_rw [hinner]
          by_cases ht : (finProdEquiv R₁.dim S₁.dim t).2 = j1
          · rw [if_pos ht]
            simp_rw [if_pos ht]
            exact rep_act_expand R₁ g w (finProdEquiv R₁.dim S₁.dim t).1
          · rw [if_neg ht]
            simp_rw [if_neg ht]
            exact kFinSum_zero.symm
        rw [he, F.map_act]
        dsimp [tensorRep]
        rw [Equiv.apply_symm_apply]
        have hS2 : ∀ j : Fin S₂.dim, S₂.act 1 (stdBasis j) j2' = if j = j2' then 1 else 0 := by
          intro j; rw [S₂.act_one]; dsimp [stdBasis]
          by_cases hj : j = j2'
          · subst hj; simp
          · rw [if_neg (Ne.symm hj), if_neg hj]
        have hinner2 : ∀ a : Fin R₂.dim,
            kFinSum (fun j : Fin S₂.dim =>
              R₂.act g (stdBasis a) i * S₂.act 1 (stdBasis j) j2' *
                F.toFun (emb w) ((finProdEquiv R₂.dim S₂.dim).symm (a, j))) =
            R₂.act g (stdBasis a) i * F.toFun (emb w) ((finProdEquiv R₂.dim S₂.dim).symm (a, j2')) := by
          intro a
          have hfn : (fun j : Fin S₂.dim =>
              R₂.act g (stdBasis a) i * S₂.act 1 (stdBasis j) j2' *
                F.toFun (emb w) ((finProdEquiv R₂.dim S₂.dim).symm (a, j))) =
              fun j : Fin S₂.dim =>
                if j = j2' then R₂.act g (stdBasis a) i * F.toFun (emb w) ((finProdEquiv R₂.dim S₂.dim).symm (a, j))
                else 0 := by
            funext j; rw [hS2 j]
            by_cases hj : j = j2' <;> simp [hj]
          rw [hfn, kFinSum_ite_eq]
        simp_rw [hinner2]
        exact (rep_act_expand R₂ g (fun a => F.toFun (emb w) ((finProdEquiv R₂.dim S₂.dim).symm (a, j2'))) i).symm
    }
    exact congrFun (hzero f u) i2
  -- Decompose v = vFinSum (fun j1 => emb_j1 (fun i1 => v (symm (i1, j1))))
  have hv_decomp : v = vFinSum (fun j1 : Fin S₁.dim =>
      fun t : Fin (tensorRep R₁ S₁).dim => if (finProdEquiv R₁.dim S₁.dim t).2 = j1 then v t else 0) := by
    funext t
    rw [vFinSum_apply]
    have hfn : (fun j1 : Fin S₁.dim => if (finProdEquiv R₁.dim S₁.dim t).2 = j1 then v t else 0) =
        fun j1 : Fin S₁.dim => if j1 = (finProdEquiv R₁.dim S₁.dim t).2 then v t else 0 := by
      funext j1; by_cases h : j1 = (finProdEquiv R₁.dim S₁.dim t).2
      · subst h; simp
      · rw [if_neg (Ne.symm h), if_neg h]
    rw [hfn, kFinSum_ite_eq]
  have hidx : idx = (finProdEquiv R₂.dim S₂.dim).symm (i2, j2) :=
    ((finProdEquiv R₂.dim S₂.dim).symm_apply_apply idx).symm
  rw [hv_decomp, linear_map_vFinSum F.toFun F.map_add F.map_smul, vFinSum_apply]
  have hzero_term : (fun j1 : Fin S₁.dim =>
      F.toFun (fun t => if (finProdEquiv R₁.dim S₁.dim t).2 = j1 then v t else 0) idx) = fun _ => 0 := by
    funext j1
    have heq : (fun t : Fin (tensorRep R₁ S₁).dim => if (finProdEquiv R₁.dim S₁.dim t).2 = j1 then v t else 0) =
        fun t : Fin (tensorRep R₁ S₁).dim => if (finProdEquiv R₁.dim S₁.dim t).2 = j1 then
          v ((finProdEquiv R₁.dim S₁.dim).symm ((finProdEquiv R₁.dim S₁.dim t).1, j1)) else 0 := by
      funext t
      by_cases h : (finProdEquiv R₁.dim S₁.dim t).2 = j1
      · rw [if_pos h, if_pos h, ← h, Prod.mk.eta]; exact congrArg v ((finProdEquiv R₁.dim S₁.dim).symm_apply_apply t).symm
      · rw [if_neg h, if_neg h]
    rw [heq]
    have hcall := hslice j1 (finProdEquiv R₂.dim S₂.dim idx).2
      (fun a => v ((finProdEquiv R₁.dim S₁.dim).symm (a, j1)))
    have hidx' : (finProdEquiv R₂.dim S₂.dim).symm (i2, (finProdEquiv R₂.dim S₂.dim idx).2) = idx := by
      -- wait: i2 was bound by rcases!
      exact hidx.symm
    exact hidx'.symm ▸ hcall
  rw [hzero_term, kFinSum_zero]
  rfl

/-- Binary tensor Schur lemma (scalar-left case): if `End(R) = k · id`, then every `F : R ⊗ S₁ -> R ⊗ S₂` factors as `id ⊗ g`. -/
private theorem tensorRep_hom_factor_left {G₁ G₂ : Type} [Group G₁] [Group G₂]
    (R : FinRep G₁ k) (hR : 0 < R.dim)
    (hRschur : ∀ f : RepHom R R, ∃ c : k, ∀ v, f.toFun v = vSmul c v)
    (S₁ S₂ : FinRep G₂ k)
    (F : RepHom (tensorRep R S₁) (tensorRep R S₂)) :
    ∃ g : RepHom S₁ S₂, ∀ v idx,
      F.toFun v idx =
        g.toFun (fun j1 => v ((finProdEquiv R.dim S₁.dim).symm ((finProdEquiv R.dim S₂.dim idx).1, j1)))
          (finProdEquiv R.dim S₂.dim idx).2 := by
  let i0 : Fin R.dim := ⟨0, hR⟩
  -- For each j1, j2, slice F at (j1, j2) -> scalar c(j1, j2)
  have hslice_scalar : ∀ (j1 : Fin S₁.dim) (j2 : Fin S₂.dim),
      ∃ c : k, ∀ (u : Fin R.dim → k) (i : Fin R.dim),
        F.toFun (fun t => if (finProdEquiv R.dim S₁.dim t).2 = j1 then u (finProdEquiv R.dim S₁.dim t).1 else 0)
          ((finProdEquiv R.dim S₂.dim).symm (i, j2)) = c * u i := by
    intro j1 j2
    let emb : (Fin R.dim → k) → (Fin (tensorRep R S₁).dim → k) :=
      fun w t => if (finProdEquiv R.dim S₁.dim t).2 = j1 then w (finProdEquiv R.dim S₁.dim t).1 else 0
    let f : RepHom R R := {
      toFun := fun w i => F.toFun (emb w) ((finProdEquiv R.dim S₂.dim).symm (i, j2))
      map_add := fun u1 u2 => by
        funext i
        have he : emb (vAdd u1 u2) = vAdd (emb u1) (emb u2) := by
          funext t; dsimp [emb, vAdd]; split <;> simp
        rw [he, F.map_add]; rfl
      map_smul := fun c w => by
        funext i
        have he : emb (vSmul c w) = vSmul c (emb w) := by
          funext t; dsimp [emb, vSmul]; split <;> simp
        rw [he, F.map_smul]; rfl
      map_act := fun g w => by
        funext i
        have he : emb (R.act g w) = (tensorRep R S₁).act (g, 1) (emb w) := by
          funext t
          dsimp [tensorRep, emb]
          have hS1 : ∀ j : Fin S₁.dim, S₁.act 1 (stdBasis j) (finProdEquiv R.dim S₁.dim t).2 =
              if j = (finProdEquiv R.dim S₁.dim t).2 then 1 else 0 := by
            intro j; rw [S₁.act_one]; dsimp [stdBasis]
            by_cases hj : j = (finProdEquiv R.dim S₁.dim t).2
            · subst hj; simp
            · rw [if_neg (Ne.symm hj), if_neg hj]
          have hinner : ∀ a : Fin R.dim,
              kFinSum (fun j : Fin S₁.dim =>
                R.act g (stdBasis a) (finProdEquiv R.dim S₁.dim t).1 *
                  S₁.act 1 (stdBasis j) (finProdEquiv R.dim S₁.dim t).2 *
                  (if (finProdEquiv R.dim S₁.dim ((finProdEquiv R.dim S₁.dim).symm (a, j))).2 = j1 then
                    w (finProdEquiv R.dim S₁.dim ((finProdEquiv R.dim S₁.dim).symm (a, j))).1 else 0)) =
              if (finProdEquiv R.dim S₁.dim t).2 = j1 then
                R.act g (stdBasis a) (finProdEquiv R.dim S₁.dim t).1 * w a
              else 0 := by
            intro a
            have hfn : (fun j : Fin S₁.dim =>
                R.act g (stdBasis a) (finProdEquiv R.dim S₁.dim t).1 *
                  S₁.act 1 (stdBasis j) (finProdEquiv R.dim S₁.dim t).2 *
                  (if (finProdEquiv R.dim S₁.dim ((finProdEquiv R.dim S₁.dim).symm (a, j))).2 = j1 then
                    w (finProdEquiv R.dim S₁.dim ((finProdEquiv R.dim S₁.dim).symm (a, j))).1 else 0)) =
                fun j : Fin S₁.dim =>
                  if j = (finProdEquiv R.dim S₁.dim t).2 then
                    if j = j1 then R.act g (stdBasis a) (finProdEquiv R.dim S₁.dim t).1 * w a else 0
                  else 0 := by
              funext j
              rw [hS1 j, Equiv.apply_symm_apply]
              by_cases hj : j = (finProdEquiv R.dim S₁.dim t).2
              · rw [if_pos hj, if_pos hj, mul_one]; by_cases hj1 : j = j1 <;> simp [hj1]
              · rw [if_neg hj, if_neg hj, mul_zero, zero_mul]
            rw [hfn, kFinSum_ite_eq]
          simp_rw [hinner]
          by_cases ht : (finProdEquiv R.dim S₁.dim t).2 = j1
          · rw [if_pos ht]; simp_rw [if_pos ht]
            exact rep_act_expand R g w (finProdEquiv R.dim S₁.dim t).1
          · rw [if_neg ht]; simp_rw [if_neg ht]; exact kFinSum_zero.symm
        rw [he, F.map_act]
        dsimp [tensorRep]
        rw [Equiv.apply_symm_apply]
        have hS2 : ∀ j : Fin S₂.dim, S₂.act 1 (stdBasis j) j2 = if j = j2 then 1 else 0 := by
          intro j; rw [S₂.act_one]; dsimp [stdBasis]
          by_cases hj : j = j2
          · subst hj; simp
          · rw [if_neg (Ne.symm hj), if_neg hj]
        have hinner2 : ∀ a : Fin R.dim,
            kFinSum (fun j : Fin S₂.dim =>
              R.act g (stdBasis a) i * S₂.act 1 (stdBasis j) j2 *
                F.toFun (emb w) ((finProdEquiv R.dim S₂.dim).symm (a, j))) =
            R.act g (stdBasis a) i * F.toFun (emb w) ((finProdEquiv R.dim S₂.dim).symm (a, j2)) := by
          intro a
          have hfn : (fun j : Fin S₂.dim =>
              R.act g (stdBasis a) i * S₂.act 1 (stdBasis j) j2 *
                F.toFun (emb w) ((finProdEquiv R.dim S₂.dim).symm (a, j))) =
              fun j : Fin S₂.dim =>
                if j = j2 then R.act g (stdBasis a) i * F.toFun (emb w) ((finProdEquiv R.dim S₂.dim).symm (a, j))
                else 0 := by
            funext j; rw [hS2 j]; by_cases hj : j = j2 <;> simp [hj]
          rw [hfn, kFinSum_ite_eq]
        simp_rw [hinner2]
        exact (rep_act_expand R g (fun a => F.toFun (emb w) ((finProdEquiv R.dim S₂.dim).symm (a, j2))) i).symm
    }
    rcases hRschur f with ⟨c, hc⟩
    exact ⟨c, fun u i => congrFun (hc u) i⟩
  -- Define g : S₁ -> S₂ explicitly using i0 : Fin R.dim (no Classical.choice needed!)
  let emb0 : (Fin S₁.dim → k) → (Fin (tensorRep R S₁).dim → k) :=
    fun w t => if (finProdEquiv R.dim S₁.dim t).1 = i0 then w (finProdEquiv R.dim S₁.dim t).2 else 0
  let gFun : (Fin S₁.dim → k) → (Fin S₂.dim → k) :=
    fun w j2 => F.toFun (emb0 w) ((finProdEquiv R.dim S₂.dim).symm (i0, j2))
  have hF_eq : ∀ v idx,
      F.toFun v idx =
        gFun (fun j1 => v ((finProdEquiv R.dim S₁.dim).symm ((finProdEquiv R.dim S₂.dim idx).1, j1)))
          (finProdEquiv R.dim S₂.dim idx).2 := by
    intro v idx
    set i2 := (finProdEquiv R.dim S₂.dim idx).1
    set j2 := (finProdEquiv R.dim S₂.dim idx).2
    have hidx : idx = (finProdEquiv R.dim S₂.dim).symm (i2, j2) :=
      ((finProdEquiv R.dim S₂.dim).symm_apply_apply idx).symm
    have hdecomp : ∀ (w : Fin (tensorRep R S₁).dim → k),
        w = vFinSum (fun j1 : Fin S₁.dim =>
          fun t : Fin (tensorRep R S₁).dim => if (finProdEquiv R.dim S₁.dim t).2 = j1 then
            w ((finProdEquiv R.dim S₁.dim).symm ((finProdEquiv R.dim S₁.dim t).1, j1)) else 0) := by
      intro w; funext t; rw [vFinSum_apply]
      have hfn : (fun j1 : Fin S₁.dim =>
          if (finProdEquiv R.dim S₁.dim t).2 = j1 then
            w ((finProdEquiv R.dim S₁.dim).symm ((finProdEquiv R.dim S₁.dim t).1, j1)) else 0) =
          fun j1 : Fin S₁.dim => if j1 = (finProdEquiv R.dim S₁.dim t).2 then w t else 0 := by
        funext j1; by_cases h : j1 = (finProdEquiv R.dim S₁.dim t).2
        · subst h; simp only [ite_true, Prod.mk.eta]; exact congrArg w ((finProdEquiv R.dim S₁.dim).symm_apply_apply t)
        · rw [if_neg (Ne.symm h), if_neg h]
      rw [hfn, kFinSum_ite_eq]
    dsimp [gFun]
    have hL : F.toFun v idx =
        kFinSum (fun j1 : Fin S₁.dim =>
          F.toFun (fun t : Fin (tensorRep R S₁).dim => if (finProdEquiv R.dim S₁.dim t).2 = j1 then
            v ((finProdEquiv R.dim S₁.dim).symm ((finProdEquiv R.dim S₁.dim t).1, j1)) else 0)
            ((finProdEquiv R.dim S₂.dim).symm (i2, j2))) := by
      conv_lhs => rw [hdecomp v, linear_map_vFinSum F.toFun F.map_add F.map_smul, vFinSum_apply, hidx]
    have hR' : F.toFun (emb0 (fun j1 => v ((finProdEquiv R.dim S₁.dim).symm (i2, j1))))
          ((finProdEquiv R.dim S₂.dim).symm (i0, j2)) =
        kFinSum (fun j1 : Fin S₁.dim =>
          F.toFun (fun t : Fin (tensorRep R S₁).dim => if (finProdEquiv R.dim S₁.dim t).2 = j1 then
            emb0 (fun j => v ((finProdEquiv R.dim S₁.dim).symm (i2, j)))
              ((finProdEquiv R.dim S₁.dim).symm ((finProdEquiv R.dim S₁.dim t).1, j1)) else 0)
            ((finProdEquiv R.dim S₂.dim).symm (i0, j2))) := by
      have hw := hdecomp (emb0 (fun j1 => v ((finProdEquiv R.dim S₁.dim).symm (i2, j1))))
      have hlin := linear_map_vFinSum F.toFun F.map_add F.map_smul
        (fun j1 : Fin S₁.dim => fun t : Fin (tensorRep R S₁).dim =>
          if (finProdEquiv R.dim S₁.dim t).2 = j1 then
            emb0 (fun j => v ((finProdEquiv R.dim S₁.dim).symm (i2, j)))
              ((finProdEquiv R.dim S₁.dim).symm ((finProdEquiv R.dim S₁.dim t).1, j1)) else 0)
      exact (congrFun (congrArg F.toFun hw |>.trans hlin) ((finProdEquiv R.dim S₂.dim).symm (i0, j2))).trans
        (vFinSum_apply _ ((finProdEquiv R.dim S₂.dim).symm (i0, j2)))
    rw [hL, hR']
    congr 1; funext j1
    rcases hslice_scalar j1 j2 with ⟨c, hc⟩
    rw [hc (fun a => v ((finProdEquiv R.dim S₁.dim).symm (a, j1))) i2]
    rw [hc (fun a => emb0 (fun j => v ((finProdEquiv R.dim S₁.dim).symm (i2, j))) ((finProdEquiv R.dim S₁.dim).symm (a, j1))) i0]
    dsimp [emb0]
    rw [Equiv.apply_symm_apply, if_pos rfl]
  let g : RepHom S₁ S₂ := {
    toFun := gFun
    map_add := fun u1 u2 => by
      funext j2; dsimp [gFun]
      have he : emb0 (vAdd u1 u2) = vAdd (emb0 u1) (emb0 u2) := by
        funext t; dsimp [emb0, vAdd]; split <;> simp
      rw [he, F.map_add]; rfl
    map_smul := fun c w => by
      funext j2; dsimp [gFun]
      have he : emb0 (vSmul c w) = vSmul c (emb0 w) := by
        funext t; dsimp [emb0, vSmul]; split <;> simp
      rw [he, F.map_smul]; rfl
    map_act := fun h w => by
      funext j2; dsimp [gFun]
      have he : emb0 (S₁.act h w) = (tensorRep R S₁).act (1, h) (emb0 w) := by
        funext t; dsimp [tensorRep, emb0]
        have hR1 : ∀ a : Fin R.dim, R.act 1 (stdBasis a) (finProdEquiv R.dim S₁.dim t).1 =
            if a = (finProdEquiv R.dim S₁.dim t).1 then 1 else 0 := by
          intro a; rw [R.act_one]; dsimp [stdBasis]
          by_cases ha : a = (finProdEquiv R.dim S₁.dim t).1
          · subst ha; simp
          · rw [if_neg (Ne.symm ha), if_neg ha]
        have houter : (fun a : Fin R.dim =>
            kFinSum (fun j : Fin S₁.dim =>
              R.act 1 (stdBasis a) (finProdEquiv R.dim S₁.dim t).1 *
                S₁.act h (stdBasis j) (finProdEquiv R.dim S₁.dim t).2 *
                (if (finProdEquiv R.dim S₁.dim ((finProdEquiv R.dim S₁.dim).symm (a, j))).1 = i0 then
                  w (finProdEquiv R.dim S₁.dim ((finProdEquiv R.dim S₁.dim).symm (a, j))).2 else 0))) =
            fun a : Fin R.dim =>
              if a = (finProdEquiv R.dim S₁.dim t).1 then
                if a = i0 then kFinSum (fun j : Fin S₁.dim => S₁.act h (stdBasis j) (finProdEquiv R.dim S₁.dim t).2 * w j) else 0
              else 0 := by
          funext a; rw [hR1 a]
          by_cases ha : a = (finProdEquiv R.dim S₁.dim t).1
          · simp only [if_pos ha]
            by_cases ha0 : a = i0
            · simp only [if_pos ha0]
              congr 1; funext j; rw [Equiv.apply_symm_apply, if_pos ha0, one_mul]
            · simp only [if_neg ha0]
              have h0 : (fun j : Fin S₁.dim =>
                  1 * S₁.act h (stdBasis j) (finProdEquiv R.dim S₁.dim t).2 *
                    (if (finProdEquiv R.dim S₁.dim ((finProdEquiv R.dim S₁.dim).symm (a, j))).1 = i0 then
                      w (finProdEquiv R.dim S₁.dim ((finProdEquiv R.dim S₁.dim).symm (a, j))).2 else 0)) = fun _ => 0 := by
                funext j; rw [Equiv.apply_symm_apply, if_neg ha0, mul_zero]
              rw [h0, kFinSum_zero]
          · simp only [if_neg ha]
            have h0 : (fun j : Fin S₁.dim =>
                0 * S₁.act h (stdBasis j) (finProdEquiv R.dim S₁.dim t).2 *
                  (if (finProdEquiv R.dim S₁.dim ((finProdEquiv R.dim S₁.dim).symm (a, j))).1 = i0 then
                    w (finProdEquiv R.dim S₁.dim ((finProdEquiv R.dim S₁.dim).symm (a, j))).2 else 0)) = fun _ => 0 := by
              funext j; rw [zero_mul, zero_mul]
            rw [h0, kFinSum_zero]
        rw [houter, kFinSum_ite_eq]
        by_cases ht : (finProdEquiv R.dim S₁.dim t).1 = i0
        · rw [if_pos ht, if_pos ht]; exact rep_act_expand S₁ h w (finProdEquiv R.dim S₁.dim t).2
        · rw [if_neg ht, if_neg ht]
      rw [he, F.map_act]
      dsimp [tensorRep]
      rw [Equiv.apply_symm_apply]
      have hR1 : ∀ a : Fin R.dim, R.act 1 (stdBasis a) i0 = if a = i0 then 1 else 0 := by
        intro a; rw [R.act_one]; dsimp [stdBasis]
        by_cases ha : a = i0
        · subst ha; simp
        · rw [if_neg (Ne.symm ha), if_neg ha]
      have houter : (fun a : Fin R.dim =>
          kFinSum (fun j : Fin S₂.dim =>
            R.act 1 (stdBasis a) i0 * S₂.act h (stdBasis j) j2 *
              F.toFun (emb0 w) ((finProdEquiv R.dim S₂.dim).symm (a, j)))) =
          fun a : Fin R.dim =>
            if a = i0 then
              kFinSum (fun j : Fin S₂.dim =>
                S₂.act h (stdBasis j) j2 * F.toFun (emb0 w) ((finProdEquiv R.dim S₂.dim).symm (a, j)))
            else 0 := by
        funext a; rw [hR1 a]
        by_cases ha : a = i0
        · simp only [if_pos ha]; congr 1; funext j; rw [one_mul]
        · simp only [if_neg ha]
          have h0 : (fun j : Fin S₂.dim => 0 * S₂.act h (stdBasis j) j2 *
              F.toFun (emb0 w) ((finProdEquiv R.dim S₂.dim).symm (a, j))) = fun _ => 0 := by
            funext j; rw [zero_mul, zero_mul]
          rw [h0, kFinSum_zero]
      rw [houter, kFinSum_ite_eq]
      exact (rep_act_expand S₂ h (fun j => F.toFun (emb0 w) ((finProdEquiv R.dim S₂.dim).symm (i0, j))) j2).symm
  }
  exact ⟨g, hF_eq⟩

end RepToolkit

section IteratedTensor

variable {k : Type} [Field k]

/-- Finite product in `k` indexed by `Fin n`. -/
private def kFinProd : ∀ {n : Nat}, (Fin n → k) → k
  | 0, _ => 1
  | _ + 1, f => kFinProd (fun i => f i.castSucc) * f (Fin.last _)

private theorem kFinProd_one : ∀ {n : Nat}, kFinProd (k := k) (fun _ : Fin n => 1) = 1
  | 0 => rfl
  | _ + 1 => by simp [kFinProd, kFinProd_one]

private theorem kFinProd_perm : ∀ {n : Nat} (σ : Equiv.Perm (Fin n)) (f : Fin n → k),
    kFinProd (fun i => f (σ i)) = kFinProd f := by
  intro n
  induction n with
  | zero => intro σ f; rfl
  | succ m ih =>
    intro σ f
    -- Factor out the element mapped to Fin.last m, identically to kFinSum_perm
    let a : Fin (m + 1) := σ.symm (Fin.last m)
    have hσa : σ a = Fin.last m := σ.apply_symm_apply (Fin.last m)
    let τ : Equiv.Perm (Fin (m + 1)) := σ * Equiv.swap a (Fin.last m)
    have hτlast : τ (Fin.last m) = Fin.last m := by
      change σ (Equiv.swap a (Fin.last m) (Fin.last m)) = Fin.last m
      rw [Equiv.swap_apply_right, hσa]
    have hτlt : ∀ i : Fin m, (τ i.castSucc).val < m := by
      intro i
      have hne : τ i.castSucc ≠ Fin.last m := fun heq =>
        castSucc_ne_last i (τ.injective (heq.trans hτlast.symm))
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (τ i.castSucc).isLt) (fun h => hne (Fin.ext h))
    have hτlt_inv : ∀ i : Fin m, (τ.symm i.castSucc).val < m := by
      intro i
      have hne : τ.symm i.castSucc ≠ Fin.last m := fun heq => by
        have h1 : i.castSucc = τ (Fin.last m) := (τ.apply_symm_apply _).symm.trans (congrArg τ heq)
        rw [hτlast] at h1
        exact castSucc_ne_last i h1
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (τ.symm i.castSucc).isLt) (fun h => hne (Fin.ext h))
    let τ' : Equiv.Perm (Fin m) := {
      toFun := fun i => ⟨(τ i.castSucc).val, hτlt i⟩
      invFun := fun i => ⟨(τ.symm i.castSucc).val, hτlt_inv i⟩
      left_inv := fun i => by
        apply Fin.ext
        change (τ.symm (⟨(τ i.castSucc).val, hτlt i⟩ : Fin m).castSucc).val = i.val
        have heq : (⟨(τ i.castSucc).val, hτlt i⟩ : Fin m).castSucc = τ i.castSucc := Fin.ext rfl
        rw [heq, τ.symm_apply_apply]; rfl
      right_inv := fun i => by
        apply Fin.ext
        change (τ (⟨(τ.symm i.castSucc).val, hτlt_inv i⟩ : Fin m).castSucc).val = i.val
        have heq : (⟨(τ.symm i.castSucc).val, hτlt_inv i⟩ : Fin m).castSucc = τ.symm i.castSucc := Fin.ext rfl
        rw [heq, τ.apply_symm_apply]; rfl
    }
    -- Helper: swapping `a` and `Fin.last m` preserves `kFinProd`
    have hswap_last : ∀ (g : Fin (m + 1) → k),
        kFinProd (fun i => g (Equiv.swap a (Fin.last m) i)) = kFinProd g := by
      intro g
      by_cases ha : a = Fin.last m
      · rw [ha]
        congr 1; funext i; simp [Equiv.swap_self]
      · have hlt : a.val < m :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) (fun h => ha (Fin.ext h))
        let a' : Fin m := ⟨a.val, hlt⟩
        have ha' : a'.castSucc = a := Fin.ext rfl
        have hsplit : ∀ (h1 h2 : Fin m → k) (x1 x2 : k),
            (∀ j : Fin m, j ≠ a' → h1 j = h2 j) →
            h1 a' = x2 → h2 a' = x1 →
            kFinProd h1 * x1 = kFinProd h2 * x2 := by
          intro h1 h2 x1 x2 hrest ha1 ha2
          have hpull : ∀ {p : Nat} (idx : Fin p) (u : Fin p → k),
              kFinProd u = kFinProd (fun j : Fin p => if j = idx then 1 else u j) * u idx := by
            intro p
            induction p with
            | zero => intro idx; exact Fin.elim0 idx
            | succ p' ihp =>
              intro idx u
              refine Fin.lastCases ?_ ?_ idx
              · change kFinProd (fun j : Fin p' => u j.castSucc) * u (Fin.last p') =
                  (kFinProd (fun j : Fin p' => if j.castSucc = Fin.last p' then 1 else u j.castSucc) *
                    (if Fin.last p' = Fin.last p' then 1 else u (Fin.last p'))) * u (Fin.last p')
                rw [if_pos rfl, mul_one]
                congr 1; congr 1; funext j; rw [if_neg (castSucc_ne_last j)]
              · intro j0
                change kFinProd (fun j : Fin p' => u j.castSucc) * u (Fin.last p') =
                  (kFinProd (fun j : Fin p' => if j.castSucc = j0.castSucc then 1 else u j.castSucc) *
                    (if Fin.last p' = j0.castSucc then 1 else u (Fin.last p'))) * u j0.castSucc
                rw [if_neg (Ne.symm (castSucc_ne_last j0))]
                have hcast : (fun j : Fin p' => if j.castSucc = j0.castSucc then 1 else u j.castSucc) =
                    fun j : Fin p' => if j = j0 then 1 else u j.castSucc := by
                  funext j
                  by_cases hj : j = j0
                  · subst hj; simp
                  · rw [if_neg (fun h : j.castSucc = j0.castSucc => hj (Fin.ext (congrArg (Fin.val : Fin (p' + 1) → Nat) h))), if_neg hj]
                rw [hcast, ihp j0 (fun j => u j.castSucc)]
                rw [mul_assoc, mul_comm (u j0.castSucc) (u (Fin.last p')), ← mul_assoc]
          rw [hpull a' h1, hpull a' h2, ha1, ha2]
          have hsame : (fun j : Fin m => if j = a' then 1 else h1 j) =
              fun j : Fin m => if j = a' then 1 else h2 j := by
            funext j
            by_cases hj : j = a'
            · simp [hj]
            · simp [hj, hrest j hj]
          rw [hsame, mul_assoc, mul_comm x2 x1, ← mul_assoc]
        change kFinProd (fun j : Fin m => g (Equiv.swap a (Fin.last m) j.castSucc)) *
            g (Equiv.swap a (Fin.last m) (Fin.last m)) =
          kFinProd (fun j : Fin m => g j.castSucc) * g (Fin.last m)
        apply hsplit
        · intro j hj
          have hne1 : j.castSucc ≠ a := fun h => hj (Fin.ext (by
            have hv := congrArg Fin.val (h.trans ha'.symm)
            exact hv))
          rw [Equiv.swap_apply_of_ne_of_ne hne1 (castSucc_ne_last j)]
        · rw [ha', Equiv.swap_apply_left]
        · rw [ha', Equiv.swap_apply_right]
    have hstep1 : kFinProd (fun i => f (σ i)) = kFinProd (fun i => f (τ i)) := by
      have h := hswap_last (fun i => f (σ i))
      exact h.symm
    rw [hstep1]
    change kFinProd (fun j : Fin m => f (τ j.castSucc)) * f (τ (Fin.last m)) =
      kFinProd (fun j : Fin m => f j.castSucc) * f (Fin.last m)
    rw [hτlast]
    congr 1
    have hfn : (fun j : Fin m => f (τ j.castSucc)) = fun j : Fin m => f (τ' j).castSucc := by
      funext j; congr 1
    rw [hfn]
    exact ih τ' (fun j => f j.castSucc)

private theorem fin_equiv_eq : ∀ {a b : Nat}, (Fin a ≃ Fin b) → a = b := by
  intro a
  induction a with
  | zero =>
    intro b e
    cases b with
    | zero => rfl
    | succ b' => exact Fin.elim0 (e.symm ⟨0, Nat.zero_lt_succ b'⟩)
  | succ a' ih =>
    intro b e
    cases b with
    | zero => exact Fin.elim0 (e ⟨0, Nat.zero_lt_succ a'⟩)
    | succ b' =>
      let y := e (Fin.last a')
      let e1 : Fin (a' + 1) ≃ Fin (b' + 1) := e.trans (Equiv.swap y (Fin.last b'))
      have he1_last : e1 (Fin.last a') = Fin.last b' := by
        change Equiv.swap y (Fin.last b') (e (Fin.last a')) = Fin.last b'
        exact Equiv.swap_apply_left y (Fin.last b')
      have hlt : ∀ i : Fin a', (e1 i.castSucc).val < b' := by
        intro i
        have hne : e1 i.castSucc ≠ Fin.last b' := fun h =>
          castSucc_ne_last i (e1.injective (h.trans he1_last.symm))
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (e1 i.castSucc).isLt) (fun h => hne (Fin.ext h))
      have hlt_inv : ∀ j : Fin b', (e1.symm j.castSucc).val < a' := by
        intro j
        have hne : e1.symm j.castSucc ≠ Fin.last a' := fun h => by
          have h1 : j.castSucc = e1 (Fin.last a') := (e1.apply_symm_apply _).symm.trans (congrArg e1 h)
          rw [he1_last] at h1
          exact castSucc_ne_last j h1
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (e1.symm j.castSucc).isLt) (fun h => hne (Fin.ext h))
      let e' : Fin a' ≃ Fin b' := {
        toFun := fun i => ⟨(e1 i.castSucc).val, hlt i⟩
        invFun := fun j => ⟨(e1.symm j.castSucc).val, hlt_inv j⟩
        left_inv := fun i => by
          apply Fin.ext
          change (e1.symm (⟨(e1 i.castSucc).val, hlt i⟩ : Fin b').castSucc).val = i.val
          have heq : (⟨(e1 i.castSucc).val, hlt i⟩ : Fin b').castSucc = e1 i.castSucc := Fin.ext rfl
          rw [heq, e1.symm_apply_apply]; rfl
        right_inv := fun j => by
          apply Fin.ext
          change (e1 (⟨(e1.symm j.castSucc).val, hlt_inv j⟩ : Fin a').castSucc).val = j.val
          have heq : (⟨(e1.symm j.castSucc).val, hlt_inv j⟩ : Fin a').castSucc = e1.symm j.castSucc := Fin.ext rfl
          rw [heq, e1.apply_symm_apply]; rfl
      }
      exact congrArg Nat.succ (ih e')

private theorem kFinSum_equiv {a b : Nat} (e : Fin a ≃ Fin b) (f : Fin b → k) :
    kFinSum (fun i : Fin a => f (e i)) = kFinSum f := by
  have hab : a = b := fin_equiv_eq e
  subst hab
  exact kFinSum_perm e f

/-- Trivial representation of dimension `d` of a group `H`. -/
private def trivRepDim (H : Type) [Group H] (k : Type) [Field k] (d : Nat) : FinRep H k where
  dim := d
  act _ v := v
  act_add _ _ _ := rfl
  act_smul _ _ _ := rfl
  act_one _ := rfl
  act_mul _ _ _ := rfl

private theorem tensorRep_act_stdBasis {G₁ G₂ : Type} [Group G₁] [Group G₂]
    (R : FinRep G₁ k) (S : FinRep G₂ k) (g1 : G₁) (g2 : G₂)
    (a b : Fin (R.dim * S.dim)) :
    (tensorRep R S).act (g1, g2) (stdBasis a) b =
      R.act g1 (stdBasis (finProdEquiv R.dim S.dim a).1) (finProdEquiv R.dim S.dim b).1 *
      S.act g2 (stdBasis (finProdEquiv R.dim S.dim a).2) (finProdEquiv R.dim S.dim b).2 := by
  dsimp [tensorRep]
  set a1 := (finProdEquiv R.dim S.dim a).1
  set a2 := (finProdEquiv R.dim S.dim a).2
  set b1 := (finProdEquiv R.dim S.dim b).1
  set b2 := (finProdEquiv R.dim S.dim b).2
  have hinner : ∀ i : Fin R.dim,
      kFinSum (fun j : Fin S.dim =>
        R.act g1 (stdBasis i) b1 * S.act g2 (stdBasis j) b2 *
          stdBasis a ((finProdEquiv R.dim S.dim).symm (i, j))) =
      if i = a1 then R.act g1 (stdBasis i) b1 * S.act g2 (stdBasis a2) b2 else 0 := by
    intro i
    have hfn : (fun j : Fin S.dim =>
        R.act g1 (stdBasis i) b1 * S.act g2 (stdBasis j) b2 *
          stdBasis a ((finProdEquiv R.dim S.dim).symm (i, j))) =
        fun j : Fin S.dim =>
          if j = a2 then (if i = a1 then R.act g1 (stdBasis i) b1 * S.act g2 (stdBasis j) b2 else 0) else 0 := by
      funext j
      dsimp [stdBasis]
      by_cases hij : (finProdEquiv R.dim S.dim).symm (i, j) = a
      · have hp : (i, j) = (a1, a2) := by
          have := congrArg (finProdEquiv R.dim S.dim) hij
          rw [Equiv.apply_symm_apply] at this
          exact this
        have hi : i = a1 := congrArg Prod.fst hp
        have hj : j = a2 := congrArg Prod.snd hp
        rw [if_pos hij, if_pos hj, if_pos hi, mul_one]
      · rw [if_neg hij, mul_zero]
        by_cases hj : j = a2
        · rw [if_pos hj]
          by_cases hi : i = a1
          · exfalso; apply hij; rw [hi, hj]
            exact (finProdEquiv R.dim S.dim).symm_apply_apply a
          · rw [if_neg hi]
        · rw [if_neg hj]
    rw [hfn, kFinSum_ite_eq]
  simp_rw [hinner]
  exact kFinSum_ite_eq a1 (fun i => R.act g1 (stdBasis i) b1 * S.act g2 (stdBasis a2) b2)

/-- Swap isomorphism `tensorRep R S ≃ tensorRep S R` along `Prod.swap`. -/
private theorem tensorRep_hom_zero_right {G₁ G₂ : Type} [Group G₁] [Group G₂]
    (R₁ R₂ : FinRep G₁ k) (S₁ S₂ : FinRep G₂ k)
    (hzero : ∀ f : RepHom S₁ S₂, ∀ v, f.toFun v = vZero)
    (F : RepHom (tensorRep R₁ S₁) (tensorRep R₂ S₂)) :
    ∀ v, F.toFun v = vZero := by
  -- Transport F across swap of factors to apply tensorRep_hom_zero_left
  let sw1 : Fin (tensorRep S₁ R₁).dim ≃ Fin (tensorRep R₁ S₁).dim :=
    (finProdEquiv S₁.dim R₁.dim).trans ((Equiv.prodComm _ _).trans (finProdEquiv R₁.dim S₁.dim).symm)
  let sw2 : Fin (tensorRep R₂ S₂).dim ≃ Fin (tensorRep S₂ R₂).dim :=
    (finProdEquiv R₂.dim S₂.dim).trans ((Equiv.prodComm _ _).trans (finProdEquiv S₂.dim R₂.dim).symm)
  have hact_sw1 : ∀ (g2 : G₂) (g1 : G₁) (u : Fin (tensorRep S₁ R₁).dim → k) (t : Fin (tensorRep R₁ S₁).dim),
      (tensorRep R₁ S₁).act (g1, g2) (fun x => u (sw1.symm x)) t =
      (tensorRep S₁ R₁).act (g2, g1) u (sw1.symm t) := by
    intro g2 g1 u t
    rw [rep_act_expand (tensorRep R₁ S₁) (g1, g2), rep_act_expand (tensorRep S₁ R₁) (g2, g1)]
    have hperm := kFinSum_equiv sw1 (fun a => (tensorRep R₁ S₁).act (g1, g2) (stdBasis a) t * u (sw1.symm a))
    rw [← hperm]
    congr 1; funext a
    rw [sw1.symm_apply_apply]
    have ha1 : (tensorRep R₁ S₁).act (g1, g2) (stdBasis (sw1 a)) t =
        R₁.act g1 (stdBasis (finProdEquiv R₁.dim S₁.dim (sw1 a)).1) (finProdEquiv R₁.dim S₁.dim t).1 *
        S₁.act g2 (stdBasis (finProdEquiv R₁.dim S₁.dim (sw1 a)).2) (finProdEquiv R₁.dim S₁.dim t).2 :=
      tensorRep_act_stdBasis R₁ S₁ g1 g2 (sw1 a) t
    have ha2 : (tensorRep S₁ R₁).act (g2, g1) (stdBasis a) (sw1.symm t) =
        S₁.act g2 (stdBasis (finProdEquiv S₁.dim R₁.dim a).1) (finProdEquiv S₁.dim R₁.dim (sw1.symm t)).1 *
        R₁.act g1 (stdBasis (finProdEquiv S₁.dim R₁.dim a).2) (finProdEquiv S₁.dim R₁.dim (sw1.symm t)).2 :=
      tensorRep_act_stdBasis S₁ R₁ g2 g1 a (sw1.symm t)
    rw [ha1, ha2]
    have h1 : finProdEquiv R₁.dim S₁.dim (sw1 a) = ((finProdEquiv S₁.dim R₁.dim a).2, (finProdEquiv S₁.dim R₁.dim a).1) :=
      (finProdEquiv R₁.dim S₁.dim).apply_symm_apply _
    have h2 : finProdEquiv S₁.dim R₁.dim (sw1.symm t) = ((finProdEquiv R₁.dim S₁.dim t).2, (finProdEquiv R₁.dim S₁.dim t).1) :=
      (finProdEquiv S₁.dim R₁.dim).apply_symm_apply _
    rw [h1, h2]; dsimp only
    rw [mul_comm (R₁.act g1 _ _)]
  have hact_sw2 : ∀ (g2 : G₂) (g1 : G₁) (w : Fin (tensorRep R₂ S₂).dim → k) (t : Fin (tensorRep S₂ R₂).dim),
      (tensorRep R₂ S₂).act (g1, g2) w (sw2.symm t) =
      (tensorRep S₂ R₂).act (g2, g1) (fun x => w (sw2.symm x)) t := by
    intro g2 g1 w t
    rw [rep_act_expand (tensorRep R₂ S₂) (g1, g2), rep_act_expand (tensorRep S₂ R₂) (g2, g1)]
    have hperm := kFinSum_equiv sw2.symm (fun a => (tensorRep R₂ S₂).act (g1, g2) (stdBasis a) (sw2.symm t) * w a)
    rw [← hperm]
    congr 1; funext a
    have ha1 : (tensorRep R₂ S₂).act (g1, g2) (stdBasis (sw2.symm a)) (sw2.symm t) =
        R₂.act g1 (stdBasis (finProdEquiv R₂.dim S₂.dim (sw2.symm a)).1) (finProdEquiv R₂.dim S₂.dim (sw2.symm t)).1 *
        S₂.act g2 (stdBasis (finProdEquiv R₂.dim S₂.dim (sw2.symm a)).2) (finProdEquiv R₂.dim S₂.dim (sw2.symm t)).2 :=
      tensorRep_act_stdBasis R₂ S₂ g1 g2 (sw2.symm a) (sw2.symm t)
    have ha2 : (tensorRep S₂ R₂).act (g2, g1) (stdBasis a) t =
        S₂.act g2 (stdBasis (finProdEquiv S₂.dim R₂.dim a).1) (finProdEquiv S₂.dim R₂.dim t).1 *
        R₂.act g1 (stdBasis (finProdEquiv S₂.dim R₂.dim a).2) (finProdEquiv S₂.dim R₂.dim t).2 :=
      tensorRep_act_stdBasis S₂ R₂ g2 g1 a t
    rw [ha1, ha2]
    have h1 : finProdEquiv R₂.dim S₂.dim (sw2.symm a) = ((finProdEquiv S₂.dim R₂.dim a).2, (finProdEquiv S₂.dim R₂.dim a).1) :=
      (finProdEquiv R₂.dim S₂.dim).apply_symm_apply _
    have h2 : finProdEquiv R₂.dim S₂.dim (sw2.symm t) = ((finProdEquiv S₂.dim R₂.dim t).2, (finProdEquiv S₂.dim R₂.dim t).1) :=
      (finProdEquiv R₂.dim S₂.dim).apply_symm_apply _
    rw [h1, h2]; dsimp only
    rw [mul_comm (R₂.act g1 _ _)]
  let F' : RepHom (tensorRep S₁ R₁) (tensorRep S₂ R₂) := {
    toFun := fun u t => F.toFun (fun x => u (sw1.symm x)) (sw2.symm t)
    map_add := fun u1 u2 => by funext t; exact congrFun (F.map_add _ _) (sw2.symm t)
    map_smul := fun c u => by funext t; exact congrFun (F.map_smul c _) (sw2.symm t)
    map_act := fun g u => by
      funext t
      have he : (fun x => (tensorRep S₁ R₁).act g u (sw1.symm x)) =
          (tensorRep R₁ S₁).act (g.2, g.1) (fun x => u (sw1.symm x)) := by
        funext x; exact (hact_sw1 g.1 g.2 u x).symm
      rw [he, F.map_act]
      exact hact_sw2 g.1 g.2 _ t
  }
  have hF' := tensorRep_hom_zero_left S₁ S₂ R₁ R₂ hzero F'
  intro v
  funext t
  have hv : v = fun x => v (sw1 (sw1.symm x)) := by funext x; rw [sw1.apply_symm_apply]
  have h0 := congrFun (hF' (fun y => v (sw1 y))) (sw2 t)
  dsimp [F', vZero] at h0
  rw [sw2.symm_apply_apply] at h0
  have heq : (fun x => v (sw1 (sw1.symm x))) = v := hv.symm
  rw [heq] at h0
  exact h0

/-- Iterated outer tensor product of representations of `H i` over `i : Fin m`. -/
private def piTensorRep : ∀ {m : Nat} {H : Fin m → Type} [∀ i, Group (H i)],
    (∀ i : Fin m, FinRep (H i) k) → FinRep (∀ i : Fin m, H i) k
  | 0, _, _, _ => trivRepDim _ k 1
  | m + 1, _, _, R =>
    let prev := piTensorRep (fun i : Fin m => R i.castSucc)
    let last := R (Fin.last m)
    let T := tensorRep prev last
    { dim := T.dim
      act := fun g v => T.act (fun i : Fin m => g i.castSucc, g (Fin.last m)) v
      act_add := fun _ u v => T.act_add _ u v
      act_smul := fun _ c v => T.act_smul _ c v
      act_one := fun v => T.act_one v
      act_mul := fun g h v => T.act_mul (fun i : Fin m => g i.castSucc, g (Fin.last m))
        (fun i : Fin m => h i.castSucc, h (Fin.last m)) v }

private theorem piTensorRep_dim : ∀ {m : Nat} {H : Fin m → Type} [∀ i, Group (H i)]
    (R : ∀ i : Fin m, FinRep (H i) k),
    (piTensorRep R).dim = natFinProd (fun i => (R i).dim)
  | 0, _, _, _ => rfl
  | m + 1, _, _, R => congrArg (· * (R (Fin.last m)).dim) (piTensorRep_dim (fun i : Fin m => R i.castSucc))

private def piTensorEquiv {m : Nat} {H : Fin m → Type} [∀ i, Group (H i)]
    (R : ∀ i : Fin m, FinRep (H i) k) :
    Fin (piTensorRep R).dim ≃ (∀ i : Fin m, Fin (R i).dim) :=
  (finCastEquiv (piTensorRep_dim R)).trans (finPiEquiv (fun i => (R i).dim))
where
  finCastEquiv {a b : Nat} (h : a = b) : Fin a ≃ Fin b :=
    { toFun := Fin.cast h
      invFun := Fin.cast h.symm
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Fin.ext rfl }

private theorem piTensorRep_act_stdBasis : ∀ {m : Nat} {H : Fin m → Type} [∀ i, Group (H i)]
    (R : ∀ i : Fin m, FinRep (H i) k) (g : ∀ i : Fin m, H i)
    (a b : Fin (piTensorRep R).dim),
    (piTensorRep R).act g (stdBasis a) b =
      kFinProd (fun i : Fin m => (R i).act (g i) (stdBasis (piTensorEquiv R a i))
        (piTensorEquiv R b i))
  | 0, _, _, _, _, a, b => by
    have hab : a = b := Fin.ext (by
      have ha : a.val < 1 := a.isLt
      have hb : b.val < 1 := b.isLt
      omega)
    subst hab
    change (if a = a then (1 : k) else 0) = 1
    rw [if_pos rfl]
  | m + 1, _, _, R, g, a, b => by
    let prev := piTensorRep (fun i : Fin m => R i.castSucc)
    let last := R (Fin.last m)
    change (tensorRep prev last).act (fun i : Fin m => g i.castSucc, g (Fin.last m)) (stdBasis a) b =
      kFinProd (fun i : Fin m =>
        (R i.castSucc).act (g i.castSucc)
          (stdBasis (piTensorEquiv R a i.castSucc))
          (piTensorEquiv R b i.castSucc)) *
      last.act (g (Fin.last m))
        (stdBasis (piTensorEquiv R a (Fin.last m)))
        (piTensorEquiv R b (Fin.last m))
    have hstep : (tensorRep prev last).act (fun i : Fin m => g i.castSucc, g (Fin.last m)) (stdBasis a) b =
        prev.act (fun i : Fin m => g i.castSucc) (stdBasis (finProdEquiv prev.dim last.dim a).1) (finProdEquiv prev.dim last.dim b).1 *
        last.act (g (Fin.last m)) (stdBasis (finProdEquiv prev.dim last.dim a).2) (finProdEquiv prev.dim last.dim b).2 :=
      tensorRep_act_stdBasis prev last (fun i : Fin m => g i.castSucc) (g (Fin.last m)) a b
    rw [hstep]
    have hprev := piTensorRep_act_stdBasis (fun i : Fin m => R i.castSucc)
      (fun i : Fin m => g i.castSucc)
      (finProdEquiv prev.dim last.dim a).1
      (finProdEquiv prev.dim last.dim b).1
    rw [hprev]
    have h1 : ∀ (x : Fin (prev.dim * last.dim)),
        (finProdEquiv (natFinProd (fun i : Fin m => (R i.castSucc).dim)) last.dim
          (Fin.cast (piTensorRep_dim R) x)) =
        (Fin.cast (piTensorRep_dim (fun i : Fin m => R i.castSucc)) (finProdEquiv prev.dim last.dim x).1,
         (finProdEquiv prev.dim last.dim x).2) :=
      fun _ => Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    have hcast_eq : ∀ (x : Fin (piTensorRep R).dim) (i : Fin m),
        piTensorEquiv R x i.castSucc =
        piTensorEquiv (fun j : Fin m => R j.castSucc) (finProdEquiv prev.dim last.dim x).1 i := by
      intro x i
      change Fin.lastCases (motive := fun t => Fin (R t).dim)
        ((finProdEquiv (natFinProd (fun j : Fin m => (R j.castSucc).dim)) last.dim (Fin.cast (piTensorRep_dim R) x)).2)
        (fun j => finPiEquiv (fun t : Fin m => (R t.castSucc).dim)
          ((finProdEquiv (natFinProd (fun j : Fin m => (R j.castSucc).dim)) last.dim (Fin.cast (piTensorRep_dim R) x)).1) j)
        i.castSucc =
        finPiEquiv (fun j : Fin m => (R j.castSucc).dim)
          (Fin.cast (piTensorRep_dim (fun j : Fin m => R j.castSucc)) (finProdEquiv prev.dim last.dim x).1) i
      rw [Fin.lastCases_castSucc, h1 x]
    have hlast_eq : ∀ (x : Fin (piTensorRep R).dim),
        piTensorEquiv R x (Fin.last m) = (finProdEquiv prev.dim last.dim x).2 := by
      intro x
      change Fin.lastCases (motive := fun t => Fin (R t).dim)
        ((finProdEquiv (natFinProd (fun j : Fin m => (R j.castSucc).dim)) last.dim (Fin.cast (piTensorRep_dim R) x)).2)
        (fun j => finPiEquiv (fun t : Fin m => (R t.castSucc).dim)
          ((finProdEquiv (natFinProd (fun j : Fin m => (R j.castSucc).dim)) last.dim (Fin.cast (piTensorRep_dim R) x)).1) j)
        (Fin.last m) = (finProdEquiv prev.dim last.dim x).2
      rw [Fin.lastCases_last, h1 x]
    congr 1
    · congr 1; funext i
      rw [hcast_eq a i, hcast_eq b i]
    · rw [hlast_eq a, hlast_eq b]

/-- Iterated tensor Schur lemma (zero case): if `Hom(R₁ i, R₂ i) = 0` for some `i`, then `Hom(⨂ R₁, ⨂ R₂) = 0`. -/
private theorem piTensorRep_hom_zero : ∀ {m : Nat} {H : Fin m → Type} [∀ i, Group (H i)]
    (R₁ R₂ : ∀ i : Fin m, FinRep (H i) k),
    (∃ i : Fin m, ∀ f : RepHom (R₁ i) (R₂ i), ∀ v, f.toFun v = vZero) →
    ∀ (F : RepHom (piTensorRep R₁) (piTensorRep R₂)) (v : Fin (piTensorRep R₁).dim → k),
      F.toFun v = vZero
  | 0, _, _, _, _, ⟨i, _⟩, _, _ => Fin.elim0 i
  | m + 1, H, _, R₁, R₂, ⟨idx, hidx⟩, F, v => by
    let prev1 := piTensorRep (fun i : Fin m => R₁ i.castSucc)
    let prev2 := piTensorRep (fun i : Fin m => R₂ i.castSucc)
    let F' : RepHom (tensorRep prev1 (R₁ (Fin.last m))) (tensorRep prev2 (R₂ (Fin.last m))) := {
      toFun := F.toFun
      map_add := F.map_add
      map_smul := F.map_smul
      map_act := fun g w => by
        let g' : ∀ i : Fin (m + 1), H i :=
          Fin.lastCases (motive := H) g.2 (fun j => g.1 j)
        have hg1 : (fun j : Fin m => g' j.castSucc) = g.1 := by funext j; simp [g']
        have hg2 : g' (Fin.last m) = g.2 := by simp [g']
        have hact := F.map_act g' w
        change F.toFun ((tensorRep prev1 (R₁ (Fin.last m))).act (fun j => g' j.castSucc, g' (Fin.last m)) w) =
          (tensorRep prev2 (R₂ (Fin.last m))).act (fun j => g' j.castSucc, g' (Fin.last m)) (F.toFun w) at hact
        rw [hg1, hg2] at hact
        exact hact
    }
    revert hidx
    refine Fin.lastCases (motive := fun idx =>
        (∀ f : RepHom (R₁ idx) (R₂ idx), ∀ u, f.toFun u = vZero) → F.toFun v = vZero) ?_ ?_ idx
    · intro hlast
      exact tensorRep_hom_zero_right prev1 prev2 (R₁ (Fin.last m)) (R₂ (Fin.last m)) hlast F' v
    · intro j hj
      have hprev : ∀ f : RepHom prev1 prev2, ∀ u, f.toFun u = vZero :=
        piTensorRep_hom_zero (fun i : Fin m => R₁ i.castSucc) (fun i : Fin m => R₂ i.castSucc) ⟨j, hj⟩
      exact tensorRep_hom_zero_left prev1 prev2 (R₁ (Fin.last m)) (R₂ (Fin.last m)) hprev F' v

/-- Iterated tensor Schur lemma (endomorphism scalar case): if each `R i` has `dim > 0` and `End(R i) = k · id`, then `End(⨂ R) = k · id`. -/
private theorem piTensorRep_hom_scalar : ∀ {m : Nat} {H : Fin m → Type} [∀ i, Group (H i)]
    (R : ∀ i : Fin m, FinRep (H i) k),
    (∀ i, 0 < (R i).dim) →
    (∀ i (f : RepHom (R i) (R i)), ∃ c : k, ∀ v, f.toFun v = vSmul c v) →
    ∀ (F : RepHom (piTensorRep R) (piTensorRep R)),
      ∃ c : k, ∀ v, F.toFun v = vSmul c v
  | 0, _, _, R, _, _, F => by
    let z0 : Fin (piTensorRep R).dim := ⟨0, Nat.zero_lt_one⟩
    refine ⟨F.toFun (stdBasis z0) z0, fun v => ?_⟩
    funext i
    have hi : i = z0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    subst hi
    have hv : v = vSmul (v z0) (stdBasis z0) := by
      funext j
      have hj : j = z0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
      subst hj; dsimp [vSmul, stdBasis]; exact (mul_one _).symm
    have hF := congrFun (congrArg F.toFun hv |>.trans (F.map_smul (v z0) (stdBasis z0))) z0
    rw [hF]
    dsimp [vSmul]
    exact mul_comm _ _
  | m + 1, H, _, R, hdim, hschur, F => by
    let prev := piTensorRep (fun i : Fin m => R i.castSucc)
    have hdim_prev : 0 < prev.dim := by
      rw [piTensorRep_dim]
      have hprod : ∀ {p : Nat} (d : Fin p → Nat), (∀ i, 0 < d i) → 0 < natFinProd d := by
        intro p; induction p with
        | zero => intro _ _; exact Nat.zero_lt_one
        | succ p' ihp => intro d hd; exact Nat.mul_pos (ihp _ (fun i => hd i.castSucc)) (hd (Fin.last p'))
      exact hprod (fun i : Fin m => (R i.castSucc).dim) (fun i => hdim i.castSucc)
    have hprev_schur := piTensorRep_hom_scalar (fun i : Fin m => R i.castSucc)
      (fun i => hdim i.castSucc) (fun i => hschur i.castSucc)
    let F' : RepHom (tensorRep prev (R (Fin.last m))) (tensorRep prev (R (Fin.last m))) := {
      toFun := F.toFun
      map_add := F.map_add
      map_smul := F.map_smul
      map_act := fun g w => by
        let g' : ∀ i : Fin (m + 1), H i :=
          Fin.lastCases (motive := H) g.2 (fun j => g.1 j)
        have hg1 : (fun j : Fin m => g' j.castSucc) = g.1 := by funext j; simp [g']
        have hg2 : g' (Fin.last m) = g.2 := by simp [g']
        have hact := F.map_act g' w
        change F.toFun ((tensorRep prev (R (Fin.last m))).act (fun j => g' j.castSucc, g' (Fin.last m)) w) =
          (tensorRep prev (R (Fin.last m))).act (fun j => g' j.castSucc, g' (Fin.last m)) (F.toFun w) at hact
        rw [hg1, hg2] at hact
        exact hact
    }
    rcases tensorRep_hom_factor_left prev hdim_prev hprev_schur (R (Fin.last m)) (R (Fin.last m)) F' with ⟨g, hg⟩
    rcases hschur (Fin.last m) g with ⟨c, hc⟩
    refine ⟨c, fun v => ?_⟩
    funext idx
    change F'.toFun v idx = vSmul c v idx
    rw [hg v idx, hc]
    dsimp [vSmul]
    congr 1
    exact congrArg v ((finProdEquiv prev.dim (R (Fin.last m)).dim).symm_apply_apply idx)

end IteratedTensor

section Colorings

private def finCastEquiv {a b : Nat} (h : a = b) : Fin a ≃ Fin b where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv := fun _ => Fin.ext rfl
  right_inv := fun _ => Fin.ext rfl

private theorem natFinSum_zero : ∀ {n : Nat}, natFinSum (fun _ : Fin n => 0) = 0
  | 0 => rfl
  | _ + 1 => by simp [natFinSum, natFinSum_zero]

private theorem natFinSum_add : ∀ {n : Nat} (f g : Fin n → Nat),
    natFinSum (fun i => f i + g i) = natFinSum f + natFinSum g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    change natFinSum (fun i => f i.castSucc + g i.castSucc) + (f (Fin.last _) + g (Fin.last _)) =
      (natFinSum (fun i => f i.castSucc) + f (Fin.last _)) + (natFinSum (fun i => g i.castSucc) + g (Fin.last _))
    rw [natFinSum_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem natFinSum_const : ∀ {n : Nat} (c : Nat), natFinSum (fun _ : Fin n => c) = n * c
  | 0, _ => by simp [natFinSum]
  | m + 1, c => by
    change natFinSum (fun _ : Fin m => c) + c = (m + 1) * c
    rw [natFinSum_const c, Nat.succ_mul]

private theorem natFinSum_ite_eq : ∀ {n : Nat} (i : Fin n) (f : Fin n → Nat),
    natFinSum (fun j : Fin n => if j = i then f j else 0) = f i := by
  intro n
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    intro i f
    refine Fin.lastCases ?_ ?_ i
    · change natFinSum (fun j : Fin m => if j.castSucc = Fin.last m then f j.castSucc else 0) +
        (if Fin.last m = Fin.last m then f (Fin.last m) else 0) = f (Fin.last m)
      have h0 : (fun j : Fin m => if j.castSucc = Fin.last m then f j.castSucc else 0) = fun _ => 0 := by
        funext j; rw [if_neg (castSucc_ne_last j)]
      rw [h0, natFinSum_zero, if_pos rfl, Nat.zero_add]
    · intro j0
      change natFinSum (fun j : Fin m => if j.castSucc = j0.castSucc then f j.castSucc else 0) +
        (if Fin.last m = j0.castSucc then f (Fin.last m) else 0) = f j0.castSucc
      rw [if_neg (Ne.symm (castSucc_ne_last j0)), Nat.add_zero]
      have hcast : (fun j : Fin m => if j.castSucc = j0.castSucc then f j.castSucc else 0) =
          fun j : Fin m => if j = j0 then f j.castSucc else 0 := by
        funext j
        by_cases hj : j = j0
        · subst hj; simp
        · rw [if_neg (fun h : j.castSucc = j0.castSucc => hj (Fin.ext (congrArg (Fin.val : Fin (m + 1) → Nat) h))), if_neg hj]
      rw [hcast]
      exact ih j0 (fun j => f j.castSucc)

private theorem natFinSum_swap : ∀ {m n : Nat} (f : Fin m → Fin n → Nat),
    natFinSum (fun i => natFinSum (fun j => f i j)) = natFinSum (fun j => natFinSum (fun i => f i j)) := by
  intro m
  induction m with
  | zero => intro _ _; exact natFinSum_zero.symm
  | succ m' ih =>
    intro n f
    change natFinSum (fun i : Fin m' => natFinSum (fun j => f i.castSucc j)) +
      natFinSum (fun j => f (Fin.last m') j) =
      natFinSum (fun j => natFinSum (fun i : Fin m' => f i.castSucc j) + f (Fin.last m') j)
    rw [ih (fun i j => f i.castSucc j), natFinSum_add]

private theorem natFinSum_perm : ∀ {n : Nat} (σ : Equiv.Perm (Fin n)) (f : Fin n → Nat),
    natFinSum (fun i => f (σ i)) = natFinSum f := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro σ f
    let a : Fin (m + 1) := σ.symm (Fin.last m)
    have hσa : σ a = Fin.last m := σ.apply_symm_apply (Fin.last m)
    let τ : Equiv.Perm (Fin (m + 1)) := σ * Equiv.swap a (Fin.last m)
    have hτlast : τ (Fin.last m) = Fin.last m := by
      change σ (Equiv.swap a (Fin.last m) (Fin.last m)) = Fin.last m
      rw [Equiv.swap_apply_right, hσa]
    have hτlt : ∀ i : Fin m, (τ i.castSucc).val < m := by
      intro i
      have hne : τ i.castSucc ≠ Fin.last m := fun heq =>
        castSucc_ne_last i (τ.injective (heq.trans hτlast.symm))
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (τ i.castSucc).isLt) (fun h => hne (Fin.ext h))
    have hτlt_inv : ∀ i : Fin m, (τ.symm i.castSucc).val < m := by
      intro i
      have hne : τ.symm i.castSucc ≠ Fin.last m := fun heq => by
        have h1 : i.castSucc = τ (Fin.last m) := (τ.apply_symm_apply _).symm.trans (congrArg τ heq)
        rw [hτlast] at h1
        exact castSucc_ne_last i h1
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (τ.symm i.castSucc).isLt) (fun h => hne (Fin.ext h))
    let τ' : Equiv.Perm (Fin m) := {
      toFun := fun i => ⟨(τ i.castSucc).val, hτlt i⟩
      invFun := fun i => ⟨(τ.symm i.castSucc).val, hτlt_inv i⟩
      left_inv := fun i => by
        apply Fin.ext
        change (τ.symm (⟨(τ i.castSucc).val, hτlt i⟩ : Fin m).castSucc).val = i.val
        have heq : (⟨(τ i.castSucc).val, hτlt i⟩ : Fin m).castSucc = τ i.castSucc := Fin.ext rfl
        rw [heq, τ.symm_apply_apply]; rfl
      right_inv := fun i => by
        apply Fin.ext
        change (τ (⟨(τ.symm i.castSucc).val, hτlt_inv i⟩ : Fin m).castSucc).val = i.val
        have heq : (⟨(τ.symm i.castSucc).val, hτlt_inv i⟩ : Fin m).castSucc = τ.symm i.castSucc := Fin.ext rfl
        rw [heq, τ.apply_symm_apply]; rfl
    }
    have hswap_last : ∀ (g : Fin (m + 1) → Nat),
        natFinSum (fun i => g (Equiv.swap a (Fin.last m) i)) = natFinSum g := by
      intro g
      by_cases ha : a = Fin.last m
      · rw [ha]; congr 1; funext i; simp [Equiv.swap_self]
      · have hlt : a.val < m :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) (fun h => ha (Fin.ext h))
        let a' : Fin m := ⟨a.val, hlt⟩
        have ha' : a'.castSucc = a := Fin.ext rfl
        have hpull : ∀ {p : Nat} (idx : Fin p) (u : Fin p → Nat),
            natFinSum u = natFinSum (fun j : Fin p => if j = idx then 0 else u j) + u idx := by
          intro p
          induction p with
          | zero => intro idx; exact Fin.elim0 idx
          | succ p' ihp =>
            intro idx u
            refine Fin.lastCases ?_ ?_ idx
            · change natFinSum (fun j : Fin p' => u j.castSucc) + u (Fin.last p') =
                (natFinSum (fun j : Fin p' => if j.castSucc = Fin.last p' then 0 else u j.castSucc) +
                  (if Fin.last p' = Fin.last p' then 0 else u (Fin.last p'))) + u (Fin.last p')
              rw [if_pos rfl, Nat.add_zero]
              congr 1; congr 1; funext j; rw [if_neg (castSucc_ne_last j)]
            · intro j0
              change natFinSum (fun j : Fin p' => u j.castSucc) + u (Fin.last p') =
                (natFinSum (fun j : Fin p' => if j.castSucc = j0.castSucc then 0 else u j.castSucc) +
                  (if Fin.last p' = j0.castSucc then 0 else u (Fin.last p'))) + u j0.castSucc
              rw [if_neg (Ne.symm (castSucc_ne_last j0))]
              have hcast : (fun j : Fin p' => if j.castSucc = j0.castSucc then 0 else u j.castSucc) =
                  fun j : Fin p' => if j = j0 then 0 else u j.castSucc := by
                funext j
                by_cases hj : j = j0
                · subst hj; simp
                · rw [if_neg (fun h : j.castSucc = j0.castSucc => hj (Fin.ext (congrArg (Fin.val : Fin (p' + 1) → Nat) h))), if_neg hj]
              rw [hcast, ihp j0 (fun j => u j.castSucc)]
              omega
        change natFinSum (fun j : Fin m => g (Equiv.swap a (Fin.last m) j.castSucc)) +
            g (Equiv.swap a (Fin.last m) (Fin.last m)) =
          natFinSum (fun j : Fin m => g j.castSucc) + g (Fin.last m)
        rw [hpull a' (fun j => g (Equiv.swap a (Fin.last m) j.castSucc)),
            hpull a' (fun j => g j.castSucc)]
        have hsame : (fun j : Fin m => if j = a' then 0 else g (Equiv.swap a (Fin.last m) j.castSucc)) =
            fun j : Fin m => if j = a' then 0 else g j.castSucc := by
          funext j
          by_cases hj : j = a'
          · simp [hj]
          · simp only [if_neg hj]
            have hne1 : j.castSucc ≠ a := fun h => hj (Fin.ext (congrArg (Fin.val : Fin (m + 1) → Nat) (h.trans ha'.symm)))
            rw [Equiv.swap_apply_of_ne_of_ne hne1 (castSucc_ne_last j)]
        rw [hsame, ha', Equiv.swap_apply_left, Equiv.swap_apply_right]
        omega
    have hstep1 : natFinSum (fun i => f (σ i)) = natFinSum (fun i => f (τ i)) :=
      (hswap_last (fun i => f (σ i))).symm
    rw [hstep1]
    change natFinSum (fun j : Fin m => f (τ j.castSucc)) + f (τ (Fin.last m)) =
      natFinSum (fun j : Fin m => f j.castSucc) + f (Fin.last m)
    rw [hτlast]
    congr 1
    have hfn : (fun j : Fin m => f (τ j.castSucc)) = fun j : Fin m => f (τ' j).castSucc := by
      funext j; congr 1
    rw [hfn]
    exact ih τ' (fun j => f j.castSucc)

private theorem natFinSum_equiv {a b : Nat} (e : Fin a ≃ Fin b) (f : Fin b → Nat) :
    natFinSum (fun i : Fin a => f (e i)) = natFinSum f := by
  have hab : a = b := fin_equiv_eq e
  subst hab
  exact natFinSum_perm e f

private theorem natFinSum_add_equiv (a b : Nat) (f : Fin (a + b) → Nat) :
    natFinSum f =
      natFinSum (fun i : Fin a => f ((finAddEquiv a b).symm (Sum.inl i))) +
      natFinSum (fun j : Fin b => f ((finAddEquiv a b).symm (Sum.inr j))) := by
  induction b with
  | zero =>
    change natFinSum f = natFinSum (fun i : Fin a => f ((finAddEquiv a 0).symm (Sum.inl i))) + 0
    conv_rhs => rw [Nat.add_zero]
    exact congrArg natFinSum (funext fun _ => congrArg f (Fin.ext rfl))
  | succ b' ih =>
    change natFinSum (fun i : Fin (a + b') => f i.castSucc) + f (Fin.last (a + b')) =
      natFinSum (fun i : Fin a => f ((finAddEquiv a (b' + 1)).symm (Sum.inl i))) +
      (natFinSum (fun j : Fin b' => f ((finAddEquiv a (b' + 1)).symm (Sum.inr j.castSucc))) +
        f ((finAddEquiv a (b' + 1)).symm (Sum.inr (Fin.last b'))))
    rw [ih (fun i : Fin (a + b') => f i.castSucc)]
    have h1 : (fun i : Fin a => f ((finAddEquiv a b').symm (Sum.inl i)).castSucc) =
        fun i : Fin a => f ((finAddEquiv a (b' + 1)).symm (Sum.inl i)) := by
      funext i; congr 1
    have h2 : (fun j : Fin b' => f ((finAddEquiv a b').symm (Sum.inr j)).castSucc) =
        fun j : Fin b' => f ((finAddEquiv a (b' + 1)).symm (Sum.inr j.castSucc)) := by
      funext j; congr 1
    have h3 : Fin.last (a + b') = (finAddEquiv a (b' + 1)).symm (Sum.inr (Fin.last b')) := by
      apply Fin.ext; rfl
    rw [h1, h2, h3, Nat.add_assoc]

private theorem natFinSum_sigma : ∀ {r : Nat} (d : Fin r → Nat) (f : (Σ i : Fin r, Fin (d i)) → Nat),
    natFinSum (fun t : Fin (natFinSum d) => f (finSumEquiv d t)) =
      natFinSum (fun i : Fin r => natFinSum (fun j : Fin (d i) => f ⟨i, j⟩)) := by
  intro r
  induction r with
  | zero => intro _ _; rfl
  | succ r' ih =>
    intro d f
    have hadd := natFinSum_add_equiv (natFinSum (fun i : Fin r' => d i.castSucc)) (d (Fin.last r'))
      (fun t => f (finSumEquiv d t))
    refine hadd.trans ?_
    change natFinSum (fun x : Fin (natFinSum (fun i : Fin r' => d i.castSucc)) =>
        f (finSumEquiv d ((finAddEquiv _ _).symm (Sum.inl x)))) +
      natFinSum (fun y : Fin (d (Fin.last r')) =>
        f (finSumEquiv d ((finAddEquiv _ _).symm (Sum.inr y)))) =
      natFinSum (fun i : Fin r' => natFinSum (fun j : Fin (d i.castSucc) => f ⟨i.castSucc, j⟩)) +
      natFinSum (fun y : Fin (d (Fin.last r')) => f ⟨Fin.last r', y⟩)
    have hL : (fun x : Fin (natFinSum (fun i : Fin r' => d i.castSucc)) =>
        f (finSumEquiv d ((finAddEquiv _ _).symm (Sum.inl x)))) =
        fun x => f ⟨(finSumEquiv (fun i : Fin r' => d i.castSucc) x).1.castSucc,
          (finSumEquiv (fun i : Fin r' => d i.castSucc) x).2⟩ := by
      funext x
      have he : finSumEquiv d ((finAddEquiv _ _).symm (Sum.inl x)) =
          ⟨(finSumEquiv (fun i : Fin r' => d i.castSucc) x).1.castSucc,
            (finSumEquiv (fun i : Fin r' => d i.castSucc) x).2⟩ := by
        have hstep := (finAddEquiv (natFinSum (fun i : Fin r' => d i.castSucc)) (d (Fin.last r'))).apply_symm_apply (Sum.inl x)
        change (match (finAddEquiv (natFinSum (fun i : Fin r' => d i.castSucc)) (d (Fin.last r')))
          ((finAddEquiv (natFinSum (fun i : Fin r' => d i.castSucc)) (d (Fin.last r'))).symm (Sum.inl x)) with
          | Sum.inl x0 => (⟨(finSumEquiv (fun i : Fin r' => d i.castSucc) x0).1.castSucc,
              (finSumEquiv (fun i : Fin r' => d i.castSucc) x0).2⟩ : Σ i : Fin (r' + 1), Fin (d i))
          | Sum.inr y0 => (⟨Fin.last r', y0⟩ : Σ i : Fin (r' + 1), Fin (d i))) = _
        rw [hstep]
      rw [he]
    have hR : (fun y : Fin (d (Fin.last r')) =>
        f (finSumEquiv d ((finAddEquiv _ _).symm (Sum.inr y)))) =
        fun y => f ⟨Fin.last r', y⟩ := by
      funext y
      have he : finSumEquiv d ((finAddEquiv _ _).symm (Sum.inr y)) = ⟨Fin.last r', y⟩ := by
        have hstep := (finAddEquiv (natFinSum (fun i : Fin r' => d i.castSucc)) (d (Fin.last r'))).apply_symm_apply (Sum.inr y)
        change (match (finAddEquiv (natFinSum (fun i : Fin r' => d i.castSucc)) (d (Fin.last r')))
          ((finAddEquiv (natFinSum (fun i : Fin r' => d i.castSucc)) (d (Fin.last r'))).symm (Sum.inr y)) with
          | Sum.inl x0 => (⟨(finSumEquiv (fun i : Fin r' => d i.castSucc) x0).1.castSucc,
              (finSumEquiv (fun i : Fin r' => d i.castSucc) x0).2⟩ : Σ i : Fin (r' + 1), Fin (d i))
          | Sum.inr y0 => (⟨Fin.last r', y0⟩ : Σ i : Fin (r' + 1), Fin (d i))) = _
        rw [hstep]
      rw [he]
    rw [hL, hR]
    congr 1
    exact ih (fun i : Fin r' => d i.castSucc) (fun p => f ⟨p.1.castSucc, p.2⟩)

private theorem natFinProd_mul : ∀ {r : Nat} (f g : Fin r → Nat),
    natFinProd (fun i => f i * g i) = natFinProd f * natFinProd g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    change natFinProd (fun i => f i.castSucc * g i.castSucc) * (f (Fin.last _) * g (Fin.last _)) =
      (natFinProd (fun i => f i.castSucc) * f (Fin.last _)) * (natFinProd (fun i => g i.castSucc) * g (Fin.last _))
    rw [natFinProd_mul (fun i => f i.castSucc) (fun i => g i.castSucc)]
    have h1 := Nat.mul_assoc (natFinProd (fun i => f i.castSucc)) (natFinProd (fun i => g i.castSucc)) (f (Fin.last _) * g (Fin.last _))
    have h2 := Nat.mul_assoc (natFinProd (fun i => f i.castSucc)) (f (Fin.last _)) (natFinProd (fun i => g i.castSucc) * g (Fin.last _))
    rw [h1, h2]
    congr 1
    rw [← Nat.mul_assoc, Nat.mul_comm (natFinProd (fun i => g i.castSucc)) (f (Fin.last _)), Nat.mul_assoc]

private theorem natFinProd_perm : ∀ {n : Nat} (σ : Equiv.Perm (Fin n)) (f : Fin n → Nat),
    natFinProd (fun i => f (σ i)) = natFinProd f := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro σ f
    let a : Fin (m + 1) := σ.symm (Fin.last m)
    have hσa : σ a = Fin.last m := σ.apply_symm_apply (Fin.last m)
    let τ : Equiv.Perm (Fin (m + 1)) := σ * Equiv.swap a (Fin.last m)
    have hτlast : τ (Fin.last m) = Fin.last m := by
      change σ (Equiv.swap a (Fin.last m) (Fin.last m)) = Fin.last m
      rw [Equiv.swap_apply_right, hσa]
    have hτlt : ∀ i : Fin m, (τ i.castSucc).val < m := by
      intro i
      have hne : τ i.castSucc ≠ Fin.last m := fun heq =>
        castSucc_ne_last i (τ.injective (heq.trans hτlast.symm))
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (τ i.castSucc).isLt) (fun h => hne (Fin.ext h))
    have hτlt_inv : ∀ i : Fin m, (τ.symm i.castSucc).val < m := by
      intro i
      have hne : τ.symm i.castSucc ≠ Fin.last m := fun heq => by
        have h1 : i.castSucc = τ (Fin.last m) := (τ.apply_symm_apply _).symm.trans (congrArg τ heq)
        rw [hτlast] at h1
        exact castSucc_ne_last i h1
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (τ.symm i.castSucc).isLt) (fun h => hne (Fin.ext h))
    let τ' : Equiv.Perm (Fin m) := {
      toFun := fun i => ⟨(τ i.castSucc).val, hτlt i⟩
      invFun := fun i => ⟨(τ.symm i.castSucc).val, hτlt_inv i⟩
      left_inv := fun i => by
        apply Fin.ext
        change (τ.symm (⟨(τ i.castSucc).val, hτlt i⟩ : Fin m).castSucc).val = i.val
        have heq : (⟨(τ i.castSucc).val, hτlt i⟩ : Fin m).castSucc = τ i.castSucc := Fin.ext rfl
        rw [heq, τ.symm_apply_apply]; rfl
      right_inv := fun i => by
        apply Fin.ext
        change (τ (⟨(τ.symm i.castSucc).val, hτlt_inv i⟩ : Fin m).castSucc).val = i.val
        have heq : (⟨(τ.symm i.castSucc).val, hτlt_inv i⟩ : Fin m).castSucc = τ.symm i.castSucc := Fin.ext rfl
        rw [heq, τ.apply_symm_apply]; rfl
    }
    have hswap_last : ∀ (g : Fin (m + 1) → Nat),
        natFinProd (fun i => g (Equiv.swap a (Fin.last m) i)) = natFinProd g := by
      intro g
      by_cases ha : a = Fin.last m
      · rw [ha]; congr 1; funext i; simp [Equiv.swap_self]
      · have hlt : a.val < m :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) (fun h => ha (Fin.ext h))
        let a' : Fin m := ⟨a.val, hlt⟩
        have ha' : a'.castSucc = a := Fin.ext rfl
        have hpull : ∀ {p : Nat} (idx : Fin p) (u : Fin p → Nat),
            natFinProd u = natFinProd (fun j : Fin p => if j = idx then 1 else u j) * u idx := by
          intro p
          induction p with
          | zero => intro idx; exact Fin.elim0 idx
          | succ p' ihp =>
            intro idx u
            refine Fin.lastCases ?_ ?_ idx
            · change natFinProd (fun j : Fin p' => u j.castSucc) * u (Fin.last p') =
                (natFinProd (fun j : Fin p' => if j.castSucc = Fin.last p' then 1 else u j.castSucc) *
                  (if Fin.last p' = Fin.last p' then 1 else u (Fin.last p'))) * u (Fin.last p')
              rw [if_pos rfl, Nat.mul_one]
              congr 1; congr 1; funext j; rw [if_neg (castSucc_ne_last j)]
            · intro j0
              change natFinProd (fun j : Fin p' => u j.castSucc) * u (Fin.last p') =
                (natFinProd (fun j : Fin p' => if j.castSucc = j0.castSucc then 1 else u j.castSucc) *
                  (if Fin.last p' = j0.castSucc then 1 else u (Fin.last p'))) * u j0.castSucc
              rw [if_neg (Ne.symm (castSucc_ne_last j0))]
              have hcast : (fun j : Fin p' => if j.castSucc = j0.castSucc then 1 else u j.castSucc) =
                  fun j : Fin p' => if j = j0 then 1 else u j.castSucc := by
                funext j
                by_cases hj : j = j0
                · subst hj; simp
                · rw [if_neg (fun h : j.castSucc = j0.castSucc => hj (Fin.ext (congrArg (Fin.val : Fin (p' + 1) → Nat) h))), if_neg hj]
              rw [hcast, ihp j0 (fun j => u j.castSucc), Nat.mul_assoc,
                  Nat.mul_comm (u j0.castSucc) (u (Fin.last p')), ← Nat.mul_assoc]
        change natFinProd (fun j : Fin m => g (Equiv.swap a (Fin.last m) j.castSucc)) *
            g (Equiv.swap a (Fin.last m) (Fin.last m)) =
          natFinProd (fun j : Fin m => g j.castSucc) * g (Fin.last m)
        rw [hpull a' (fun j => g (Equiv.swap a (Fin.last m) j.castSucc)),
            hpull a' (fun j => g j.castSucc)]
        have hsame : (fun j : Fin m => if j = a' then 1 else g (Equiv.swap a (Fin.last m) j.castSucc)) =
            fun j : Fin m => if j = a' then 1 else g j.castSucc := by
          funext j
          by_cases hj : j = a'
          · simp [hj]
          · simp only [if_neg hj]
            have hne1 : j.castSucc ≠ a := fun h => hj (Fin.ext (congrArg (Fin.val : Fin (m + 1) → Nat) (h.trans ha'.symm)))
            rw [Equiv.swap_apply_of_ne_of_ne hne1 (castSucc_ne_last j)]
        rw [hsame, ha', Equiv.swap_apply_left, Equiv.swap_apply_right,
            Nat.mul_assoc, Nat.mul_comm (g (Fin.last m)) (g a), ← Nat.mul_assoc]
    have hstep1 : natFinProd (fun i => f (σ i)) = natFinProd (fun i => f (τ i)) :=
      (hswap_last (fun i => f (σ i))).symm
    rw [hstep1]
    change natFinProd (fun j : Fin m => f (τ j.castSucc)) * f (τ (Fin.last m)) =
      natFinProd (fun j : Fin m => f j.castSucc) * f (Fin.last m)
    rw [hτlast]
    congr 1
    have hfn : (fun j : Fin m => f (τ j.castSucc)) = fun j : Fin m => f (τ' j).castSucc := by
      funext j; congr 1
    rw [hfn]
    exact ih τ' (fun j => f j.castSucc)

private theorem natFinProd_equiv {a b : Nat} (e : Fin a ≃ Fin b) (f : Fin b → Nat) :
    natFinProd (fun i : Fin a => f (e i)) = natFinProd f := by
  have hab : a = b := fin_equiv_eq e
  subst hab
  exact natFinProd_perm e f

private theorem natFinProd_const : ∀ {n : Nat} (c : Nat), natFinProd (fun _ : Fin n => c) = c ^ n
  | 0, _ => rfl
  | m + 1, c => by
    change natFinProd (fun _ : Fin m => c) * c = c ^ (m + 1)
    rw [natFinProd_const c, Nat.pow_succ]

private theorem natFinProd_add_equiv (a b : Nat) (f : Fin (a + b) → Nat) :
    natFinProd f =
      natFinProd (fun i : Fin a => f ((finAddEquiv a b).symm (Sum.inl i))) *
      natFinProd (fun j : Fin b => f ((finAddEquiv a b).symm (Sum.inr j))) := by
  induction b with
  | zero =>
    change natFinProd f = natFinProd (fun i : Fin a => f ((finAddEquiv a 0).symm (Sum.inl i))) * 1
    rw [Nat.mul_one]
    exact congrArg natFinProd (funext fun _ => congrArg f (Fin.ext rfl))
  | succ b' ih =>
    change natFinProd (fun i : Fin (a + b') => f i.castSucc) * f (Fin.last (a + b')) =
      natFinProd (fun i : Fin a => f ((finAddEquiv a (b' + 1)).symm (Sum.inl i))) *
      (natFinProd (fun j : Fin b' => f ((finAddEquiv a (b' + 1)).symm (Sum.inr j.castSucc))) *
        f ((finAddEquiv a (b' + 1)).symm (Sum.inr (Fin.last b'))))
    rw [ih (fun i : Fin (a + b') => f i.castSucc)]
    have h1 : (fun i : Fin a => f ((finAddEquiv a b').symm (Sum.inl i)).castSucc) =
        fun i : Fin a => f ((finAddEquiv a (b' + 1)).symm (Sum.inl i)) := by
      funext i; congr 1
    have h2 : (fun j : Fin b' => f ((finAddEquiv a b').symm (Sum.inr j)).castSucc) =
        fun j : Fin b' => f ((finAddEquiv a (b' + 1)).symm (Sum.inr j.castSucc)) := by
      funext j; congr 1
    have h3 : Fin.last (a + b') = (finAddEquiv a (b' + 1)).symm (Sum.inr (Fin.last b')) := by
      apply Fin.ext; rfl
    rw [h1, h2, h3, Nat.mul_assoc]

private theorem natFinProd_sigma : ∀ {r : Nat} (d : Fin r → Nat) (f : (Σ i : Fin r, Fin (d i)) → Nat),
    natFinProd (fun t : Fin (natFinSum d) => f (finSumEquiv d t)) =
      natFinProd (fun i : Fin r => natFinProd (fun j : Fin (d i) => f ⟨i, j⟩)) := by
  intro r
  induction r with
  | zero => intro _ _; rfl
  | succ r' ih =>
    intro d f
    have hadd := natFinProd_add_equiv (natFinSum (fun i : Fin r' => d i.castSucc)) (d (Fin.last r'))
      (fun t => f (finSumEquiv d t))
    refine hadd.trans ?_
    change natFinProd (fun x : Fin (natFinSum (fun i : Fin r' => d i.castSucc)) =>
        f (finSumEquiv d ((finAddEquiv _ _).symm (Sum.inl x)))) *
      natFinProd (fun y : Fin (d (Fin.last r')) =>
        f (finSumEquiv d ((finAddEquiv _ _).symm (Sum.inr y)))) =
      natFinProd (fun i : Fin r' => natFinProd (fun j : Fin (d i.castSucc) => f ⟨i.castSucc, j⟩)) *
      natFinProd (fun y : Fin (d (Fin.last r')) => f ⟨Fin.last r', y⟩)
    have hL : (fun x : Fin (natFinSum (fun i : Fin r' => d i.castSucc)) =>
        f (finSumEquiv d ((finAddEquiv _ _).symm (Sum.inl x)))) =
        fun x => f ⟨(finSumEquiv (fun i : Fin r' => d i.castSucc) x).1.castSucc,
          (finSumEquiv (fun i : Fin r' => d i.castSucc) x).2⟩ := by
      funext x
      have he : finSumEquiv d ((finAddEquiv _ _).symm (Sum.inl x)) =
          ⟨(finSumEquiv (fun i : Fin r' => d i.castSucc) x).1.castSucc,
            (finSumEquiv (fun i : Fin r' => d i.castSucc) x).2⟩ := by
        have hstep := (finAddEquiv (natFinSum (fun i : Fin r' => d i.castSucc)) (d (Fin.last r'))).apply_symm_apply (Sum.inl x)
        change (match (finAddEquiv (natFinSum (fun i : Fin r' => d i.castSucc)) (d (Fin.last r')))
          ((finAddEquiv (natFinSum (fun i : Fin r' => d i.castSucc)) (d (Fin.last r'))).symm (Sum.inl x)) with
          | Sum.inl x0 => (⟨(finSumEquiv (fun i : Fin r' => d i.castSucc) x0).1.castSucc,
              (finSumEquiv (fun i : Fin r' => d i.castSucc) x0).2⟩ : Σ i : Fin (r' + 1), Fin (d i))
          | Sum.inr y0 => (⟨Fin.last r', y0⟩ : Σ i : Fin (r' + 1), Fin (d i))) = _
        rw [hstep]
      rw [he]
    have hR : (fun y : Fin (d (Fin.last r')) =>
        f (finSumEquiv d ((finAddEquiv _ _).symm (Sum.inr y)))) =
        fun y => f ⟨Fin.last r', y⟩ := by
      funext y
      have he : finSumEquiv d ((finAddEquiv _ _).symm (Sum.inr y)) = ⟨Fin.last r', y⟩ := by
        have hstep := (finAddEquiv (natFinSum (fun i : Fin r' => d i.castSucc)) (d (Fin.last r'))).apply_symm_apply (Sum.inr y)
        change (match (finAddEquiv (natFinSum (fun i : Fin r' => d i.castSucc)) (d (Fin.last r')))
          ((finAddEquiv (natFinSum (fun i : Fin r' => d i.castSucc)) (d (Fin.last r'))).symm (Sum.inr y)) with
          | Sum.inl x0 => (⟨(finSumEquiv (fun i : Fin r' => d i.castSucc) x0).1.castSucc,
              (finSumEquiv (fun i : Fin r' => d i.castSucc) x0).2⟩ : Σ i : Fin (r' + 1), Fin (d i))
          | Sum.inr y0 => (⟨Fin.last r', y0⟩ : Σ i : Fin (r' + 1), Fin (d i))) = _
        rw [hstep]
      rw [he]
    rw [hL, hR]
    congr 1
    exact ih (fun i : Fin r' => d i.castSucc) (fun p => f ⟨p.1.castSucc, p.2⟩)

/-- Number of positions in `Fin n` assigned color `i` by `c`. -/
private def countColor {n r : Nat} (c : Fin n → Fin r) (i : Fin r) : Nat :=
  natFinSum (fun t : Fin n => if c t = i then 1 else 0)

private theorem countColor_sum {n r : Nat} (c : Fin n → Fin r) :
    natFinSum (countColor c) = n := by
  change natFinSum (fun i => natFinSum (fun t : Fin n => if c t = i then 1 else 0)) = n
  rw [natFinSum_swap]
  have h1 : (fun t : Fin n => natFinSum (fun i : Fin r => if c t = i then 1 else 0)) = fun _ => 1 := by
    funext t
    have hflip : (fun i : Fin r => if c t = i then 1 else 0) =
        fun i : Fin r => if i = c t then 1 else 0 := by
      funext i; by_cases h : i = c t
      · subst h; simp
      · rw [if_neg (Ne.symm h), if_neg h]
    rw [hflip, natFinSum_ite_eq (c t) (fun _ => 1)]
  rw [h1, natFinSum_const, Nat.mul_one]

private theorem countColor_perm {n r : Nat} (σ : Equiv.Perm (Fin n)) (c : Fin n → Fin r) (i : Fin r) :
    countColor (fun t => c (σ t)) i = countColor c i :=
  natFinSum_perm σ (fun t => if c t = i then 1 else 0)

private instance instDecidableEqFinFun {n r : Nat} : DecidableEq (Fin n → Fin r) :=
  fun f g => decidable_of_iff (∀ t : Fin n, f t = g t) ⟨funext, congrFun⟩

/-- Colorings of `Fin n` with prescribed color counts `sizes`. -/
private abbrev Coloring {r : Nat} (sizes : Fin r → Nat) (n : Nat) :=
  { c : Fin n → Fin r // ∀ i : Fin r, countColor c i = sizes i }

/-- Constructive bijection `Fin n ≃ Σ i : Fin r, Fin (countColor c i)` preserving color. -/
private def colorEquiv : ∀ {n r : Nat} (c : Fin n → Fin r),
    Fin n ≃ Σ i : Fin r, Fin (countColor c i)
  | 0, _, _ =>
    { toFun := fun t => Fin.elim0 t
      invFun := fun p => Fin.elim0 p.2
      left_inv := fun t => Fin.elim0 t
      right_inv := fun p => Fin.elim0 p.2 }
  | m + 1, r, c =>
    let c' : Fin m → Fin r := fun t => c t.castSucc
    let i0 : Fin r := c (Fin.last m)
    let e' := colorEquiv c'
    have hcnt : ∀ i : Fin r, countColor c i = countColor c' i + (if i0 = i then 1 else 0) :=
      fun _ => rfl
    let toF : Fin (m + 1) → Σ i : Fin r, Fin (countColor c i) :=
      Fin.lastCases
        ⟨i0, ⟨countColor c' i0, by rw [hcnt i0, if_pos rfl]; exact Nat.lt_succ_self _⟩⟩
        (fun j =>
          let p := e' j
          ⟨p.1, ⟨p.2.val, by rw [hcnt p.1]; exact Nat.lt_of_lt_of_le p.2.isLt (Nat.le_add_right _ _)⟩⟩)
    { toFun := toF
      invFun := fun p =>
        if h : p.2.val < countColor c' p.1 then
          (e'.symm ⟨p.1, ⟨p.2.val, h⟩⟩).castSucc
        else
          Fin.last m
      left_inv := fun t => by
        refine Fin.lastCases ?_ ?_ t
        · have hlast : toF (Fin.last m) =
              ⟨i0, ⟨countColor c' i0, by rw [hcnt i0, if_pos rfl]; exact Nat.lt_succ_self _⟩⟩ :=
            Fin.lastCases_last
          dsimp only
          rw [hlast]; exact dif_neg (Nat.lt_irrefl _)
        · intro j
          have hcs : toF j.castSucc =
              ⟨(e' j).1, ⟨(e' j).2.val, by rw [hcnt (e' j).1]; exact Nat.lt_of_lt_of_le (e' j).2.isLt (Nat.le_add_right _ _)⟩⟩ :=
            Fin.lastCases_castSucc j
          dsimp only
          rw [hcs, dif_pos (e' j).2.isLt]
          have heq : (⟨(e' j).1, ⟨(e' j).2.val, (e' j).2.isLt⟩⟩ : Σ i : Fin r, Fin (countColor c' i)) = e' j := by
            rcases e' j with ⟨a, b⟩; rfl
          rw [heq, e'.symm_apply_apply]
      right_inv := fun p => by
        rcases p with ⟨i, x⟩
        dsimp only
        by_cases hx : x.val < countColor c' i
        · rw [dif_pos hx]
          have hcs : toF (e'.symm ⟨i, ⟨x.val, hx⟩⟩).castSucc =
              ⟨(e' (e'.symm ⟨i, ⟨x.val, hx⟩⟩)).1,
               ⟨(e' (e'.symm ⟨i, ⟨x.val, hx⟩⟩)).2.val,
                by rw [hcnt (e' (e'.symm ⟨i, ⟨x.val, hx⟩⟩)).1]; exact Nat.lt_of_lt_of_le (e' _).2.isLt (Nat.le_add_right _ _)⟩⟩ :=
            Fin.lastCases_castSucc _
          rw [hcs]
          have heq : e' (e'.symm ⟨i, ⟨x.val, hx⟩⟩) = ⟨i, ⟨x.val, hx⟩⟩ := e'.apply_symm_apply _
          have hf : (e' (e'.symm ⟨i, ⟨x.val, hx⟩⟩)).1 = i := congrArg Sigma.fst heq
          apply Sigma.ext hf
          have hv : (e' (e'.symm ⟨i, ⟨x.val, hx⟩⟩)).2.val = x.val := by
            rw [heq]
          have hfin : ∀ {a b : Nat} (ha : a = b) (u : Fin a) (v : Fin b), u.val = v.val → HEq u v := by
            intro a b ha u v huv; subst ha; exact heq_of_eq (Fin.ext huv)
          exact hfin (congrArg (countColor c) hf) _ x hv
        · rw [dif_neg hx]
          have hlast : toF (Fin.last m) =
              ⟨i0, ⟨countColor c' i0, by rw [hcnt i0, if_pos rfl]; exact Nat.lt_succ_self _⟩⟩ :=
            Fin.lastCases_last
          rw [hlast]
          have hlt0 : x.val < countColor c' i + (if i0 = i then 1 else 0) := hcnt i ▸ x.isLt
          have hi : i0 = i := by
            by_contra hne
            rw [if_neg hne] at hlt0
            omega
          subst hi
          rw [if_pos rfl] at hlt0
          have hval : x.val = countColor c' i0 := by omega
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hval.symm)) }

private theorem colorEquiv_fst : ∀ {n r : Nat} (c : Fin n → Fin r) (t : Fin n),
    (colorEquiv c t).1 = c t
  | 0, _, _, t => Fin.elim0 t
  | m + 1, _, c, t => by
    refine Fin.lastCases ?_ ?_ t
    · simp only [colorEquiv, Equiv.coe_fn_mk, Fin.lastCases_last]
    · intro j
      simp only [colorEquiv, Equiv.coe_fn_mk, Fin.lastCases_castSucc]
      exact colorEquiv_fst (fun s : Fin m => c s.castSucc) j

/-- Canonical base coloring of `Fin n` with counts `sizes`. -/
private def baseColor {r n : Nat} (sizes : Fin r → Nat) (hsum : natFinSum sizes = n) :
    Coloring sizes n :=
  ⟨fun t => (finSumEquiv sizes (Fin.cast hsum.symm t)).1, fun i => by
    dsimp [countColor]
    have h1 := natFinSum_equiv (finCastEquiv hsum)
      (fun t : Fin n => if (finSumEquiv sizes (Fin.cast hsum.symm t)).1 = i then 1 else 0)
    rw [← h1]
    have h2 : (fun t : Fin (natFinSum sizes) =>
        if (finSumEquiv sizes (Fin.cast hsum.symm (finCastEquiv hsum t))).1 = i then 1 else 0) =
        fun t : Fin (natFinSum sizes) => if (finSumEquiv sizes t).1 = i then 1 else 0 := by
      funext t; congr 2
    rw [h2, natFinSum_sigma sizes (fun p => if p.1 = i then 1 else 0)]
    have h3 : (fun j : Fin r => natFinSum (fun _ : Fin (sizes j) => if j = i then 1 else 0)) =
        fun j : Fin r => if j = i then sizes j else 0 := by
      funext j
      by_cases hj : j = i
      · simp [hj, natFinSum_const]
      · simp [hj, natFinSum_zero]
    rw [h3, natFinSum_ite_eq i sizes]⟩

/-- Canonical bijection `Fin n ≃ Σ i, Fin (sizes i)` for a coloring `c`. -/
private def canonPos {r n : Nat} {sizes : Fin r → Nat} (c : Coloring sizes n) :
    Fin n ≃ Σ i : Fin r, Fin (sizes i) :=
  (colorEquiv c.val).trans (Equiv.sigmaCongrRight (fun i => finCastEquiv (c.property i)))

private theorem canonPos_fst {r n : Nat} {sizes : Fin r → Nat} (c : Coloring sizes n) (t : Fin n) :
    (canonPos c t).1 = c.val t := by
  dsimp [canonPos]
  exact colorEquiv_fst c.val t

/-- Canonical block equivalence `Fin n ≃ Σ i, Fin (sizes i)`. -/
private def blockEquiv {r n : Nat} (sizes : Fin r → Nat) (hsum : natFinSum sizes = n) :
    Fin n ≃ Σ i : Fin r, Fin (sizes i) :=
  (finCastEquiv hsum.symm).trans (finSumEquiv sizes)

/-- Canonical coset representative `canonPerm c ∈ S_n` mapping `baseColor` to `c`, with `canonPerm baseColor = 1`. -/
private def canonPerm {r n : Nat} (sizes : Fin r → Nat) (hsum : natFinSum sizes = n)
    (c : Coloring sizes n) : Equiv.Perm (Fin n) :=
  if c = baseColor sizes hsum then 1 else (blockEquiv sizes hsum).trans (canonPos c).symm

private theorem canonPerm_base {r n : Nat} (sizes : Fin r → Nat) (hsum : natFinSum sizes = n) :
    canonPerm sizes hsum (baseColor sizes hsum) = 1 :=
  if_pos rfl

private theorem canonPerm_color {r n : Nat} (sizes : Fin r → Nat) (hsum : natFinSum sizes = n)
    (c : Coloring sizes n) (t : Fin n) :
    c.val (canonPerm sizes hsum c t) = (baseColor sizes hsum).val t := by
  dsimp [canonPerm]
  by_cases hc : c = baseColor sizes hsum
  · subst hc; simp
  · rw [if_neg hc]
    have h1 := canonPos_fst c ((canonPos c).symm (blockEquiv sizes hsum t))
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm

/-- Embed `S_{sizes}` into `S_n` acting within each color block of `baseColor`. -/
private def blockPerm {r n : Nat} (sizes : Fin r → Nat) (hsum : natFinSum sizes = n)
    (τ : ∀ i : Fin r, Equiv.Perm (Fin (sizes i))) : Equiv.Perm (Fin n) :=
  ((blockEquiv sizes hsum).trans (Equiv.sigmaCongrRight τ)).trans (blockEquiv sizes hsum).symm

private theorem blockPerm_one {r n : Nat} (sizes : Fin r → Nat) (hsum : natFinSum sizes = n) :
    blockPerm sizes hsum 1 = 1 := by
  apply Equiv.ext; intro t
  dsimp [blockPerm]
  have h1 : Equiv.sigmaCongrRight (fun i : Fin r => (1 : Equiv.Perm (Fin (sizes i)))) (blockEquiv sizes hsum t) =
      blockEquiv sizes hsum t := by
    rcases blockEquiv sizes hsum t with ⟨i, j⟩; rfl
  change (blockEquiv sizes hsum).symm (Equiv.sigmaCongrRight (fun i => (1 : Equiv.Perm (Fin (sizes i)))) (blockEquiv sizes hsum t)) = t
  rw [h1, Equiv.symm_apply_apply]

private theorem blockPerm_mul {r n : Nat} (sizes : Fin r → Nat) (hsum : natFinSum sizes = n)
    (τ₁ τ₂ : ∀ i : Fin r, Equiv.Perm (Fin (sizes i))) :
    blockPerm sizes hsum (τ₁ * τ₂) = blockPerm sizes hsum τ₁ * blockPerm sizes hsum τ₂ := by
  apply Equiv.ext; intro t
  change (blockEquiv sizes hsum).symm (Equiv.sigmaCongrRight (τ₁ * τ₂) (blockEquiv sizes hsum t)) =
    (blockEquiv sizes hsum).symm (Equiv.sigmaCongrRight τ₁
      (blockEquiv sizes hsum ((blockEquiv sizes hsum).symm (Equiv.sigmaCongrRight τ₂ (blockEquiv sizes hsum t)))))
  rw [Equiv.apply_symm_apply]
  congr 1

private theorem blockPerm_color {r n : Nat} (sizes : Fin r → Nat) (hsum : natFinSum sizes = n)
    (τ : ∀ i : Fin r, Equiv.Perm (Fin (sizes i))) (t : Fin n) :
    (baseColor sizes hsum).val (blockPerm sizes hsum τ t) = (baseColor sizes hsum).val t := by
  change (blockEquiv sizes hsum ((blockEquiv sizes hsum).symm
    (Equiv.sigmaCongrRight τ (blockEquiv sizes hsum t)))).1 = (blockEquiv sizes hsum t).1
  rw [(blockEquiv sizes hsum).apply_symm_apply]
  rfl

/-- Extract the block-permutation tuple from any `σ ∈ S_n` preserving `baseColor`. -/
private def extractBlockPerm {r n : Nat} (sizes : Fin r → Nat) (hsum : natFinSum sizes = n)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ t, (baseColor sizes hsum).val (σ t) = (baseColor sizes hsum).val t) :
    ∀ i : Fin r, Equiv.Perm (Fin (sizes i)) := by
  intro i
  have hσ_inv : ∀ t, (baseColor sizes hsum).val (σ.symm t) = (baseColor sizes hsum).val t := by
    intro t
    have h1 := hσ (σ.symm t)
    rw [σ.apply_symm_apply] at h1
    exact h1.symm
  have hfst : ∀ j : Fin (sizes i), (blockEquiv sizes hsum (σ ((blockEquiv sizes hsum).symm ⟨i, j⟩))).1 = i := by
    intro j
    have h1 := hσ ((blockEquiv sizes hsum).symm ⟨i, j⟩)
    change (blockEquiv sizes hsum (σ ((blockEquiv sizes hsum).symm ⟨i, j⟩))).1 =
      (blockEquiv sizes hsum ((blockEquiv sizes hsum).symm ⟨i, j⟩)).1 at h1
    rw [Equiv.apply_symm_apply] at h1
    exact h1
  have hfst_inv : ∀ j : Fin (sizes i), (blockEquiv sizes hsum (σ.symm ((blockEquiv sizes hsum).symm ⟨i, j⟩))).1 = i := by
    intro j
    have h1 := hσ_inv ((blockEquiv sizes hsum).symm ⟨i, j⟩)
    change (blockEquiv sizes hsum (σ.symm ((blockEquiv sizes hsum).symm ⟨i, j⟩))).1 =
      (blockEquiv sizes hsum ((blockEquiv sizes hsum).symm ⟨i, j⟩)).1 at h1
    rw [Equiv.apply_symm_apply] at h1
    exact h1
  exact {
    toFun := fun j => Fin.cast (congrArg sizes (hfst j))
      (blockEquiv sizes hsum (σ ((blockEquiv sizes hsum).symm ⟨i, j⟩))).2
    invFun := fun j => Fin.cast (congrArg sizes (hfst_inv j))
      (blockEquiv sizes hsum (σ.symm ((blockEquiv sizes hsum).symm ⟨i, j⟩))).2
    left_inv := fun j => by
      have hp : (⟨i, Fin.cast (congrArg sizes (hfst j))
          (blockEquiv sizes hsum (σ ((blockEquiv sizes hsum).symm ⟨i, j⟩))).2⟩ : Σ a : Fin r, Fin (sizes a)) =
          blockEquiv sizes hsum (σ ((blockEquiv sizes hsum).symm ⟨i, j⟩)) := by
        have hfin : ∀ {a b : Nat} (h : a = b) (u : Fin a), HEq (Fin.cast h u) u := by
          intro a b h u; subst h; rfl
        exact Sigma.ext (hfst j).symm (hfin (congrArg sizes (hfst j)) _)
      apply Fin.ext
      change (blockEquiv sizes hsum (σ.symm ((blockEquiv sizes hsum).symm ⟨i, _⟩))).2.val = j.val
      rw [hp, Equiv.symm_apply_apply, σ.symm_apply_apply, Equiv.apply_symm_apply]
    right_inv := fun j => by
      have hp : (⟨i, Fin.cast (congrArg sizes (hfst_inv j))
          (blockEquiv sizes hsum (σ.symm ((blockEquiv sizes hsum).symm ⟨i, j⟩))).2⟩ : Σ a : Fin r, Fin (sizes a)) =
          blockEquiv sizes hsum (σ.symm ((blockEquiv sizes hsum).symm ⟨i, j⟩)) := by
        have hfin : ∀ {a b : Nat} (h : a = b) (u : Fin a), HEq (Fin.cast h u) u := by
          intro a b h u; subst h; rfl
        exact Sigma.ext (hfst_inv j).symm (hfin (congrArg sizes (hfst_inv j)) _)
      apply Fin.ext
      change (blockEquiv sizes hsum (σ ((blockEquiv sizes hsum).symm ⟨i, _⟩))).2.val = j.val
      rw [hp, Equiv.symm_apply_apply, σ.apply_symm_apply, Equiv.apply_symm_apply]
  }

private theorem blockPerm_extract {r n : Nat} (sizes : Fin r → Nat) (hsum : natFinSum sizes = n)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ t, (baseColor sizes hsum).val (σ t) = (baseColor sizes hsum).val t) :
    blockPerm sizes hsum (extractBlockPerm sizes hsum σ hσ) = σ := by
  apply Equiv.ext; intro t
  dsimp [blockPerm]
  apply (blockEquiv sizes hsum).injective
  rw [Equiv.apply_symm_apply]
  rcases hbt : blockEquiv sizes hsum t with ⟨i, j⟩
  have ht : t = (blockEquiv sizes hsum).symm ⟨i, j⟩ := by
    rw [← hbt, Equiv.symm_apply_apply]
  have h1 : (blockEquiv sizes hsum (σ t)).1 = i := by
    have := hσ t
    change (blockEquiv sizes hsum (σ t)).1 = (blockEquiv sizes hsum t).1 at this
    rw [hbt] at this
    exact this
  apply Sigma.ext h1.symm
  have hfin_val : ∀ {a b : Nat} (h : a = b) (u : Fin a) (v : Fin b), u.val = v.val → HEq u v := by
    intro a b h u v huv; subst h; exact heq_of_eq (Fin.ext huv)
  refine hfin_val (congrArg sizes h1.symm) _ _ ?_
  change (blockEquiv sizes hsum (σ ((blockEquiv sizes hsum).symm ⟨i, j⟩))).2.val =
    (blockEquiv sizes hsum (σ t)).2.val
  rw [← ht]

private theorem extract_blockPerm {r n : Nat} (sizes : Fin r → Nat) (hsum : natFinSum sizes = n)
    (τ : ∀ i : Fin r, Equiv.Perm (Fin (sizes i)))
    (h : ∀ t, (baseColor sizes hsum).val (blockPerm sizes hsum τ t) = (baseColor sizes hsum).val t) :
    extractBlockPerm sizes hsum (blockPerm sizes hsum τ) h = τ := by
  funext i; apply Equiv.ext; intro j; apply Fin.ext
  change (blockEquiv sizes hsum (blockPerm sizes hsum τ ((blockEquiv sizes hsum).symm ⟨i, j⟩))).2.val = (τ i j).val
  dsimp [blockPerm]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- Action of `σ ∈ S_n` on a coloring: `(actColor σ c) t = c (σ⁻¹ t)`. -/
private def actColor {r n : Nat} {sizes : Fin r → Nat} (σ : Equiv.Perm (Fin n)) (c : Coloring sizes n) :
    Coloring sizes n :=
  ⟨fun t => c.val (σ.symm t), fun i => (countColor_perm σ.symm c.val i).trans (c.property i)⟩

private theorem actColor_one {r n : Nat} {sizes : Fin r → Nat} (c : Coloring sizes n) :
    actColor 1 c = c :=
  Subtype.ext rfl

private theorem actColor_mul {r n : Nat} {sizes : Fin r → Nat} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (c : Coloring sizes n) :
    actColor (σ₁ * σ₂) c = actColor σ₁ (actColor σ₂ c) := by
  apply Subtype.ext; funext t
  change c.val ((σ₁ * σ₂)⁻¹ t) = c.val (σ₂⁻¹ (σ₁⁻¹ t))
  rw [mul_inv_rev, Equiv.Perm.mul_apply]

/-- Complete duplicate-free list of all functions `Fin n -> Fin r`. -/
private def allFuns : (n r : Nat) → List (Fin n → Fin r)
  | 0, _ => [Fin.elim0]
  | m + 1, r =>
    (allFuns m r).flatMap (fun f =>
      (List.finRange r).map (fun x => Fin.lastCases x f))

private theorem mem_allFuns : ∀ (n r : Nat) (f : Fin n → Fin r), f ∈ allFuns n r
  | 0, _, f => by
    simp only [allFuns, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | m + 1, r, f => by
    simp only [allFuns, List.mem_flatMap, List.mem_map]
    refine ⟨fun j : Fin m => f j.castSucc, mem_allFuns m r _, f (Fin.last m), List.mem_finRange _, ?_⟩
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp

private theorem nodup_flatMap_of_disjoint {α β : Type} (l : List α) (f : α → List β)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    rw [List.flatMap_cons, List.nodup_append]
    have ha_not_t : a ∉ t := (List.nodup_cons.mp hl).1
    have ht : t.Nodup := (List.nodup_cons.mp hl).2
    refine ⟨hf a (List.mem_cons_self ..),
      ih ht (fun x hx => hf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne),
      fun y hy1 z hy2 => ?_⟩
    intro hEq
    subst hEq
    rw [List.mem_flatMap] at hy2
    rcases hy2 with ⟨b, hbt, hyb⟩
    have hne : a ≠ b := fun h => ha_not_t (h ▸ hbt)
    exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hbt) hne y hy1 hyb

private theorem nodup_allFuns : ∀ (n r : Nat), (allFuns n r).Nodup
  | 0, _ => by simp [allFuns]
  | m + 1, r => by
    dsimp [allFuns]
    refine nodup_flatMap_of_disjoint (allFuns m r) _ (nodup_allFuns m r) ?_ ?_
    · intro f _
      have hmap : ∀ {α β : Type} (g : α → β) (hg : ∀ a b, g a = g b → a = b) {l : List α}, l.Nodup → (l.map g).Nodup := by
        intro α β g hg l hl
        induction l with
        | nil => exact List.Pairwise.nil
        | cons a t ih =>
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hmem => ?_, ih (List.nodup_cons.mp hl).2⟩
          rw [List.mem_map] at hmem
          rcases hmem with ⟨b, hbt, hEq⟩
          exact (List.nodup_cons.mp hl).1 (hg b a hEq ▸ hbt)
      exact hmap (fun x : Fin r => (Fin.lastCases x f : Fin (m + 1) → Fin r)) (fun x y hxy => by
        have := congrFun hxy (Fin.last m)
        simpa using this) (List.nodup_finRange r)
    · intro f1 _ f2 _ hne g hg1 hg2
      simp only [List.mem_map] at hg1 hg2
      rcases hg1 with ⟨x1, _, rfl⟩
      rcases hg2 with ⟨x2, _, hEq⟩
      apply hne; funext j
      have := congrFun hEq j.castSucc
      simpa using this.symm

/-- Generic equivalence `Fin L.length ≃ α` from a complete duplicate-free list `L : List α`. -/
private def listEquivOfNodup {α : Type} [DecidableEq α] (L : List α)
    (hnodup : L.Nodup) (hmem : ∀ x : α, x ∈ L) : Fin L.length ≃ α where
  toFun := fun i => L.get i
  invFun := fun x => ⟨L.idxOf x, List.idxOf_lt_length_iff.mpr (hmem x)⟩
  left_inv := fun i => by
    apply Fin.ext
    change L.idxOf (L.get i) = i.val
    exact List.Nodup.idxOf_getElem hnodup i.val i.isLt
  right_inv := fun x => by
    change L[L.idxOf x]'(List.idxOf_lt_length_iff.mpr (hmem x)) = x
    exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem x))

/-- Complete duplicate-free list of colorings with prescribed counts `sizes`. -/
private def coloringList {r : Nat} (sizes : Fin r → Nat) (n : Nat) : List (Coloring sizes n) :=
  (allFuns n r).filterMap (fun f =>
    if h : ∀ i : Fin r, countColor f i = sizes i then some ⟨f, h⟩ else none)

private theorem mem_coloringList {r : Nat} (sizes : Fin r → Nat) (n : Nat) (c : Coloring sizes n) :
    c ∈ coloringList sizes n := by
  dsimp [coloringList]
  rw [List.mem_filterMap]
  refine ⟨c.val, mem_allFuns n r c.val, ?_⟩
  rw [dif_pos c.property]

private theorem nodup_coloringList {r : Nat} (sizes : Fin r → Nat) (n : Nat) :
    (coloringList sizes n).Nodup := by
  dsimp [coloringList]
  have hgen : ∀ (l : List (Fin n → Fin r)), l.Nodup →
      (l.filterMap (fun f => if h : ∀ i : Fin r, countColor f i = sizes i then some (⟨f, h⟩ : Coloring sizes n) else none)).Nodup := by
    intro l hl
    induction l with
    | nil => exact List.Pairwise.nil
    | cons a t ih =>
      have ha : a ∉ t := (List.nodup_cons.mp hl).1
      have ht : t.Nodup := (List.nodup_cons.mp hl).2
      dsimp [List.filterMap]
      split
      · exact ih ht
      · rw [List.nodup_cons]
        refine ⟨fun hmem => ?_, ih ht⟩
        rw [List.mem_filterMap] at hmem
        rcases hmem with ⟨b, hbt, hEq⟩
        split at hEq
        · cases hEq
          rename_i hb heq_a
          split at heq_a
          · cases heq_a; exact ha hbt
          · cases heq_a
        · cases hEq
  exact hgen (allFuns n r) (nodup_allFuns n r)

private def numColorings {r : Nat} (sizes : Fin r → Nat) (n : Nat) : Nat :=
  (coloringList sizes n).length

private def coloringEnum {r : Nat} (sizes : Fin r → Nat) (n : Nat) :
    Fin (numColorings sizes n) ≃ Coloring sizes n :=
  listEquivOfNodup (coloringList sizes n) (nodup_coloringList sizes n) (mem_coloringList sizes n)

/-- Multinomial identity: `numColorings sizes n * ∏_i sizes_i! = n!`. -/
private theorem numColorings_mul_fact {r n : Nat} (sizes : Fin r → Nat) (hsum : natFinSum sizes = n) :
    numColorings sizes n * natFinProd (fun i => natFact (sizes i)) = natFact n := by
  -- Bijection Fin (numColorings * ∏ sizes_i!) ≃ Coloring × (∀ i, Perm (Fin (sizes i))) ≃ Perm (Fin n) ≃ Fin n!
  let e1 : Fin (numColorings sizes n * natFinProd (fun i => natFact (sizes i))) ≃
      Coloring sizes n × (∀ i : Fin r, Equiv.Perm (Fin (sizes i))) :=
    (finProdEquiv (numColorings sizes n) (natFinProd (fun i => natFact (sizes i)))).trans
      (Equiv.prodCongr (coloringEnum sizes n)
        ((finPiEquiv (fun i => natFact (sizes i))).trans
          (Equiv.piCongrRight (fun i => permEnum (sizes i)))))
  let e2 : Coloring sizes n × (∀ i : Fin r, Equiv.Perm (Fin (sizes i))) ≃ Equiv.Perm (Fin n) := {
    toFun := fun p => canonPerm sizes hsum p.1 * blockPerm sizes hsum p.2
    invFun := fun σ =>
      let c := actColor σ (baseColor sizes hsum)
      let τ0 : Equiv.Perm (Fin n) := (canonPerm sizes hsum c)⁻¹ * σ
      have hτ0 : ∀ t, (baseColor sizes hsum).val (τ0 t) = (baseColor sizes hsum).val t := by
        intro t
        have hc1 := canonPerm_color sizes hsum c (τ0 t)
        have hmul : canonPerm sizes hsum c (τ0 t) = σ t := by
          change (canonPerm sizes hsum c * ((canonPerm sizes hsum c)⁻¹ * σ)) t = σ t
          rw [← mul_assoc, mul_inv_cancel, one_mul]
        rw [hmul] at hc1
        change (baseColor sizes hsum).val (σ.symm (σ t)) = (baseColor sizes hsum).val (τ0 t) at hc1
        rw [σ.symm_apply_apply] at hc1
        exact hc1.symm
      (c, extractBlockPerm sizes hsum τ0 hτ0)
    left_inv := fun p => by
      rcases p with ⟨c, τ⟩
      have hc : actColor (canonPerm sizes hsum c * blockPerm sizes hsum τ) (baseColor sizes hsum) = c := by
        apply Subtype.ext; funext t
        change (baseColor sizes hsum).val ((canonPerm sizes hsum c * blockPerm sizes hsum τ)⁻¹ t) = c.val t
        rw [mul_inv_rev, Equiv.Perm.mul_apply]
        have hbp_inv : ∀ x, (baseColor sizes hsum).val ((blockPerm sizes hsum τ)⁻¹ x) = (baseColor sizes hsum).val x := by
          intro x
          have h1 := blockPerm_color sizes hsum τ ((blockPerm sizes hsum τ).symm x)
          rw [Equiv.apply_symm_apply] at h1
          exact h1.symm
        rw [hbp_inv]
        have h1 := canonPerm_color sizes hsum c ((canonPerm sizes hsum c)⁻¹ t)
        have h2 : canonPerm sizes hsum c ((canonPerm sizes hsum c)⁻¹ t) = t :=
          (canonPerm sizes hsum c).apply_symm_apply t
        rw [h2] at h1
        exact h1.symm
      apply Prod.ext
      · exact hc
      · dsimp only
        have hτeq : (canonPerm sizes hsum (actColor (canonPerm sizes hsum c * blockPerm sizes hsum τ) (baseColor sizes hsum)))⁻¹ *
            (canonPerm sizes hsum c * blockPerm sizes hsum τ) = blockPerm sizes hsum τ := by
          rw [hc, ← mul_assoc, inv_mul_cancel, one_mul]
        have hcongr : ∀ (σ1 σ2 : Equiv.Perm (Fin n)) (h1 h2), σ1 = σ2 →
            extractBlockPerm sizes hsum σ1 h1 = extractBlockPerm sizes hsum σ2 h2 := by
          intro σ1 σ2 h1 h2 heq; subst heq; rfl
        rw [hcongr _ _ _ (blockPerm_color sizes hsum τ) hτeq]
        exact extract_blockPerm sizes hsum τ (blockPerm_color sizes hsum τ)
    right_inv := fun σ => by
      dsimp only
      rw [blockPerm_extract, ← mul_assoc, mul_inv_cancel, one_mul]
  }
  exact fin_equiv_eq ((e1.trans e2).trans (permEnum n).symm)

end Colorings

section WreathIrrep

variable {G : Type} [Group G] {k : Type} [Field k] {r n : Nat}

/-- Base `G^n`-representation `⨂_t W_{c₀(t)}` for a multipartition `Λ`. -/
private def baseGRep (irrG : Fin r → FinRep G k) (Λ : Multipartition r n) :
    FinRep (Fin n → G) k :=
  piTensorRep (fun t : Fin n => irrG ((baseColor Λ.sizes Λ.sum_sizes).val t))

/-- Base `S_{n_vec}`-representation `⨂_i S^{λ^(i)}` for a multipartition `Λ`. -/
private def baseSRep (irrSym : ∀ (m : Nat), Partition m → FinRep (Equiv.Perm (Fin m)) k)
    (Λ : Multipartition r n) :
    FinRep (∀ i : Fin r, Equiv.Perm (Fin (Λ.sizes i))) k :=
  piTensorRep (fun i : Fin r => irrSym (Λ.sizes i) (Λ.diags i))

/-- Fiber representation `baseGRep Λ ⊗ baseSRep Λ`. -/
private def fiberRep (irrG : Fin r → FinRep G k)
    (irrSym : ∀ (m : Nat), Partition m → FinRep (Equiv.Perm (Fin m)) k)
    (Λ : Multipartition r n) :
    FinRep ((Fin n → G) × (∀ i : Fin r, Equiv.Perm (Fin (Λ.sizes i)))) k :=
  tensorRep (baseGRep irrG Λ) (baseSRep irrSym Λ)

private theorem baseGRep_dim (irrG : Fin r → FinRep G k) (Λ : Multipartition r n) :
    (baseGRep irrG Λ).dim = natFinProd (fun i : Fin r => (irrG i).dim ^ (Λ.sizes i)) := by
  dsimp [baseGRep]
  rw [piTensorRep_dim]
  have h1 := natFinProd_equiv (finCastEquiv Λ.sum_sizes)
    (fun t : Fin n => (irrG ((baseColor Λ.sizes Λ.sum_sizes).val t)).dim)
  rw [← h1]
  have h2 : (fun t : Fin (natFinSum Λ.sizes) =>
      (irrG ((baseColor Λ.sizes Λ.sum_sizes).val (finCastEquiv Λ.sum_sizes t))).dim) =
      fun t : Fin (natFinSum Λ.sizes) => (irrG (finSumEquiv Λ.sizes t).1).dim := by
    funext t; dsimp [baseColor, finCastEquiv]; congr 3
  rw [h2, natFinProd_sigma Λ.sizes (fun p => (irrG p.1).dim)]
  congr 1; funext i
  exact natFinProd_const (irrG i).dim

private theorem baseSRep_dim (irrSym : ∀ (m : Nat), Partition m → FinRep (Equiv.Perm (Fin m)) k)
    (Λ : Multipartition r n) :
    (baseSRep irrSym Λ).dim = natFinProd (fun i : Fin r => (irrSym (Λ.sizes i) (Λ.diags i)).dim) :=
  piTensorRep_dim _

/-- Coordinate permutation on `Fin (baseGRep irrG Λ).dim` induced by a color-preserving `τ ∈ S_n`. -/
private def permBaseGIdx (irrG : Fin r → FinRep G k) (Λ : Multipartition r n)
    (τ : Equiv.Perm (Fin n))
    (hτ : ∀ t, (baseColor Λ.sizes Λ.sum_sizes).val (τ t) = (baseColor Λ.sizes Λ.sum_sizes).val t) :
    Equiv.Perm (Fin (baseGRep irrG Λ).dim) :=
  let e := piTensorEquiv (fun t : Fin n => irrG ((baseColor Λ.sizes Λ.sum_sizes).val t))
  have hτ_inv : ∀ t, (baseColor Λ.sizes Λ.sum_sizes).val (τ.symm t) = (baseColor Λ.sizes Λ.sum_sizes).val t := by
    intro t
    have h1 := hτ (τ.symm t)
    rw [τ.apply_symm_apply] at h1
    exact h1.symm
  { toFun := fun idx => e.symm (fun t =>
      Fin.cast (congrArg (fun i => (irrG i).dim) (hτ t)) (e idx (τ t)))
    invFun := fun idx => e.symm (fun t =>
      Fin.cast (congrArg (fun i => (irrG i).dim) (hτ_inv t)) (e idx (τ.symm t)))
    left_inv := fun idx => by
      dsimp only
      rw [e.apply_symm_apply]
      have hfn : (fun t => Fin.cast (congrArg (fun i => (irrG i).dim) (hτ_inv t))
          (Fin.cast (congrArg (fun i => (irrG i).dim) (hτ (τ.symm t))) (e idx (τ (τ.symm t))))) = e idx := by
        funext t
        apply Fin.ext
        change (e idx (τ (τ.symm t))).val = (e idx t).val
        rw [τ.apply_symm_apply]
      rw [hfn]; exact e.symm_apply_apply idx
    right_inv := fun idx => by
      dsimp only
      rw [e.apply_symm_apply]
      have hfn : (fun t => Fin.cast (congrArg (fun i => (irrG i).dim) (hτ t))
          (Fin.cast (congrArg (fun i => (irrG i).dim) (hτ_inv (τ t))) (e idx (τ.symm (τ t))))) = e idx := by
        funext t
        apply Fin.ext
        change (e idx (τ.symm (τ t))).val = (e idx t).val
        rw [τ.symm_apply_apply]
      rw [hfn]; exact e.symm_apply_apply idx }

private theorem permBaseGIdx_one (irrG : Fin r → FinRep G k) (Λ : Multipartition r n)
    (h1 : ∀ t, (baseColor Λ.sizes Λ.sum_sizes).val ((1 : Equiv.Perm (Fin n)) t) = (baseColor Λ.sizes Λ.sum_sizes).val t) :
    permBaseGIdx irrG Λ 1 h1 = 1 := by
  apply Equiv.ext; intro idx
  change (piTensorEquiv (fun s => irrG ((baseColor Λ.sizes Λ.sum_sizes).val s))).symm
    (fun t => Fin.cast (congrArg (fun i => (irrG i).dim) (h1 t))
      (piTensorEquiv (fun s => irrG ((baseColor Λ.sizes Λ.sum_sizes).val s)) idx t)) = idx
  have hfn : (fun t => Fin.cast (congrArg (fun i => (irrG i).dim) (h1 t))
      (piTensorEquiv (fun s => irrG ((baseColor Λ.sizes Λ.sum_sizes).val s)) idx t)) =
      piTensorEquiv (fun s => irrG ((baseColor Λ.sizes Λ.sum_sizes).val s)) idx := by
    funext t; apply Fin.ext; rfl
  rw [hfn]
  exact (piTensorEquiv (fun s => irrG ((baseColor Λ.sizes Λ.sum_sizes).val s))).symm_apply_apply idx

private theorem permBaseGIdx_mul (irrG : Fin r → FinRep G k) (Λ : Multipartition r n)
    (τ₁ τ₂ : Equiv.Perm (Fin n))
    (h1 : ∀ t, (baseColor Λ.sizes Λ.sum_sizes).val (τ₁ t) = (baseColor Λ.sizes Λ.sum_sizes).val t)
    (h2 : ∀ t, (baseColor Λ.sizes Λ.sum_sizes).val (τ₂ t) = (baseColor Λ.sizes Λ.sum_sizes).val t)
    (h12 : ∀ t, (baseColor Λ.sizes Λ.sum_sizes).val ((τ₁ * τ₂) t) = (baseColor Λ.sizes Λ.sum_sizes).val t) :
    permBaseGIdx irrG Λ (τ₁ * τ₂) h12 = permBaseGIdx irrG Λ τ₂ h2 * permBaseGIdx irrG Λ τ₁ h1 := by
  apply Equiv.ext; intro idx
  dsimp [permBaseGIdx]
  change (piTensorEquiv _).symm _ = (piTensorEquiv _).symm (fun t =>
    Fin.cast _ (piTensorEquiv _ ((piTensorEquiv _).symm _) (τ₂ t)))
  rw [Equiv.apply_symm_apply]
  congr 1

/-- Linear permutation operator on `baseGRep` space: `(permBaseG τ v) a = v (permBaseGIdx τ a)`. -/
private def permBaseG (irrG : Fin r → FinRep G k) (Λ : Multipartition r n)
    (τ : Equiv.Perm (Fin n))
    (hτ : ∀ t, (baseColor Λ.sizes Λ.sum_sizes).val (τ t) = (baseColor Λ.sizes Λ.sum_sizes).val t)
    (v : Fin (baseGRep irrG Λ).dim → k) : Fin (baseGRep irrG Λ).dim → k :=
  fun a => v (permBaseGIdx irrG Λ τ hτ a)

private theorem permBaseG_comm_act (irrG : Fin r → FinRep G k) (Λ : Multipartition r n)
    (τ : Equiv.Perm (Fin n))
    (hτ : ∀ t, (baseColor Λ.sizes Λ.sum_sizes).val (τ t) = (baseColor Λ.sizes Λ.sum_sizes).val t)
    (g : Fin n → G) (v : Fin (baseGRep irrG Λ).dim → k) :
    permBaseG irrG Λ τ hτ ((baseGRep irrG Λ).act g v) =
    (baseGRep irrG Λ).act (fun t => g (τ.symm t)) (permBaseG irrG Λ τ hτ v) := by
  funext b
  dsimp [permBaseG]
  rw [rep_act_expand (baseGRep irrG Λ) g v, rep_act_expand (baseGRep irrG Λ) (fun t => g (τ.symm t))]
  have hperm := kFinSum_perm (permBaseGIdx irrG Λ τ hτ)
    (fun a => (baseGRep irrG Λ).act g (stdBasis a) (permBaseGIdx irrG Λ τ hτ b) * v a)
  rw [← hperm]
  congr 1; funext a
  congr 1
  have hp1 := piTensorRep_act_stdBasis (fun t : Fin n => irrG ((baseColor Λ.sizes Λ.sum_sizes).val t))
    g (permBaseGIdx irrG Λ τ hτ a) (permBaseGIdx irrG Λ τ hτ b)
  have hp2 := piTensorRep_act_stdBasis (fun t : Fin n => irrG ((baseColor Λ.sizes Λ.sum_sizes).val t))
    (fun t => g (τ.symm t)) a b
  change (piTensorRep (fun t : Fin n => irrG ((baseColor Λ.sizes Λ.sum_sizes).val t))).act g
      (stdBasis (permBaseGIdx irrG Λ τ hτ a)) (permBaseGIdx irrG Λ τ hτ b) =
    (piTensorRep (fun t : Fin n => irrG ((baseColor Λ.sizes Λ.sum_sizes).val t))).act
      (fun t => g (τ.symm t)) (stdBasis a) b
  rw [hp1, hp2]
  have hprod := kFinProd_perm τ
    (fun t : Fin n => (irrG ((baseColor Λ.sizes Λ.sum_sizes).val t)).act (g (τ.symm t))
      (stdBasis (piTensorEquiv (fun s => irrG ((baseColor Λ.sizes Λ.sum_sizes).val s)) a t))
      (piTensorEquiv (fun s => irrG ((baseColor Λ.sizes Λ.sum_sizes).val s)) b t))
  rw [← hprod]
  congr 1; funext t
  rw [τ.symm_apply_apply]
  have heq_a : piTensorEquiv (fun s => irrG ((baseColor Λ.sizes Λ.sum_sizes).val s)) (permBaseGIdx irrG Λ τ hτ a) t =
      Fin.cast (congrArg (fun i => (irrG i).dim) (hτ t))
        (piTensorEquiv (fun s => irrG ((baseColor Λ.sizes Λ.sum_sizes).val s)) a (τ t)) :=
    congrFun ((piTensorEquiv (fun s => irrG ((baseColor Λ.sizes Λ.sum_sizes).val s))).apply_symm_apply _) t
  have heq_b : piTensorEquiv (fun s => irrG ((baseColor Λ.sizes Λ.sum_sizes).val s)) (permBaseGIdx irrG Λ τ hτ b) t =
      Fin.cast (congrArg (fun i => (irrG i).dim) (hτ t))
        (piTensorEquiv (fun s => irrG ((baseColor Λ.sizes Λ.sum_sizes).val s)) b (τ t)) :=
    congrFun ((piTensorEquiv (fun s => irrG ((baseColor Λ.sizes Λ.sum_sizes).val s))).apply_symm_apply _) t
  rw [heq_a, heq_b]
  have hcast_act : ∀ {i j : Fin r} (hij : i = j) (x : G) (u v0 : Fin (irrG i).dim),
      (irrG j).act x (stdBasis (Fin.cast (congrArg (fun a => (irrG a).dim) hij) u))
        (Fin.cast (congrArg (fun a => (irrG a).dim) hij) v0) =
      (irrG i).act x (stdBasis u) v0 := by
    intro i j hij x u v0; subst hij; rfl
  exact hcast_act (hτ t) (g t) _ _

/-- Linear permutation operator on `fiberRep` space acting on the `baseG` factor. -/
private def permFiber (irrG : Fin r → FinRep G k)
    (irrSym : ∀ (m : Nat), Partition m → FinRep (Equiv.Perm (Fin m)) k)
    (Λ : Multipartition r n)
    (τ : Equiv.Perm (Fin n))
    (hτ : ∀ t, (baseColor Λ.sizes Λ.sum_sizes).val (τ t) = (baseColor Λ.sizes Λ.sum_sizes).val t)
    (w : Fin (fiberRep irrG irrSym Λ).dim → k) : Fin (fiberRep irrG irrSym Λ).dim → k :=
  fun f =>
    let p := finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim f
    w ((finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim).symm (permBaseGIdx irrG Λ τ hτ p.1, p.2))

private theorem permFiber_comm_act (irrG : Fin r → FinRep G k)
    (irrSym : ∀ (m : Nat), Partition m → FinRep (Equiv.Perm (Fin m)) k)
    (Λ : Multipartition r n)
    (τ : Equiv.Perm (Fin n))
    (hτ : ∀ t, (baseColor Λ.sizes Λ.sum_sizes).val (τ t) = (baseColor Λ.sizes Λ.sum_sizes).val t)
    (g : Fin n → G) (ρ : ∀ i : Fin r, Equiv.Perm (Fin (Λ.sizes i)))
    (w : Fin (fiberRep irrG irrSym Λ).dim → k) :
    permFiber irrG irrSym Λ τ hτ ((fiberRep irrG irrSym Λ).act (g, ρ) w) =
    (fiberRep irrG irrSym Λ).act (fun t => g (τ.symm t), ρ) (permFiber irrG irrSym Λ τ hτ w) := by
  funext f
  set a := (finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim f).1
  set b := (finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim f).2
  change (fiberRep irrG irrSym Λ).act (g, ρ) w
      ((finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim).symm (permBaseGIdx irrG Λ τ hτ a, b)) =
    (fiberRep irrG irrSym Λ).act (fun t => g (τ.symm t), ρ) (permFiber irrG irrSym Λ τ hτ w) f
  dsimp [fiberRep, tensorRep]
  rw [Equiv.apply_symm_apply]
  -- Swap `permBaseGIdx τ` across the `i : Fin (baseGRep).dim` sum
  have hperm := kFinSum_perm (permBaseGIdx irrG Λ τ hτ)
    (fun i : Fin (baseGRep irrG Λ).dim =>
      kFinSum (fun j : Fin (baseSRep irrSym Λ).dim =>
        (baseGRep irrG Λ).act g (stdBasis i) (permBaseGIdx irrG Λ τ hτ a) *
        (baseSRep irrSym Λ).act ρ (stdBasis j) b *
        w ((finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim).symm (i, j))))
  rw [← hperm]
  congr 1; funext i
  congr 1; funext j
  dsimp [permFiber]
  rw [Equiv.apply_symm_apply]
  congr 1; congr 1
  -- Show (baseGRep.act g (stdBasis (permIdx i)) (permIdx a)) = (baseGRep.act (g ∘ τ⁻¹) (stdBasis i) a)
  have h1 := congrFun (permBaseG_comm_act irrG Λ τ hτ g (stdBasis (k := k) (permBaseGIdx irrG Λ τ hτ i))) a
  dsimp [permBaseG] at h1
  have hstd : permBaseG irrG Λ τ hτ (stdBasis (k := k) (permBaseGIdx irrG Λ τ hτ i)) = stdBasis (k := k) i := by
    funext x; dsimp [permBaseG, stdBasis]
    by_cases hx : x = i
    · subst hx; simp
    · rw [if_neg hx, if_neg (fun h => hx ((permBaseGIdx irrG Λ τ hτ).injective h))]
  rw [hstd] at h1
  exact h1

/-- Cocycle permutation `(canonPerm c')⁻¹ * σ * canonPerm (actColor σ⁻¹ c')` preserves `baseColor`. -/
private theorem cocycle_preserves_base {r n : Nat} (sizes : Fin r → Nat) (hsum : natFinSum sizes = n)
    (σ : Equiv.Perm (Fin n)) (c' : Coloring sizes n) (t : Fin n) :
    (baseColor sizes hsum).val
      (((canonPerm sizes hsum c')⁻¹ * σ * canonPerm sizes hsum (actColor σ⁻¹ c')) t) =
    (baseColor sizes hsum).val t := by
  have hc1 := canonPerm_color sizes hsum c'
    (((canonPerm sizes hsum c')⁻¹ * σ * canonPerm sizes hsum (actColor σ⁻¹ c')) t)
  have hmul : canonPerm sizes hsum c'
      (((canonPerm sizes hsum c')⁻¹ * σ * canonPerm sizes hsum (actColor σ⁻¹ c')) t) =
      σ (canonPerm sizes hsum (actColor σ⁻¹ c') t) := by
    change (canonPerm sizes hsum c' * ((canonPerm sizes hsum c')⁻¹ * σ * canonPerm sizes hsum (actColor σ⁻¹ c'))) t = _
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]; rfl
  rw [hmul] at hc1
  have hc2 := canonPerm_color sizes hsum (actColor σ⁻¹ c') t
  change c'.val ((σ⁻¹)⁻¹ (canonPerm sizes hsum (actColor σ⁻¹ c') t)) = (baseColor sizes hsum).val t at hc2
  rw [inv_inv] at hc2
  exact hc1.symm.trans hc2

/-- The natural irreducible representation `V^Λ` of `G ≀ S_n` associated to a multipartition `Λ`. -/
private def wreathIrrep (irrG : Fin r → FinRep G k)
    (irrSym : ∀ (m : Nat), Partition m → FinRep (Equiv.Perm (Fin m)) k)
    (Λ : Multipartition r n) : FinRep (WreathProd G n) k where
  dim := numColorings Λ.sizes n * (fiberRep irrG irrSym Λ).dim
  act x v :=
    fun idx =>
      let p := finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim idx
      let c' := coloringEnum Λ.sizes n p.1
      let c := actColor x.perm⁻¹ c'
      let c_idx := (coloringEnum Λ.sizes n).symm c
      let τ_perm := (canonPerm Λ.sizes Λ.sum_sizes c')⁻¹ * x.perm * canonPerm Λ.sizes Λ.sum_sizes c
      let hτ := cocycle_preserves_base Λ.sizes Λ.sum_sizes x.perm c'
      let τ_blk := extractBlockPerm Λ.sizes Λ.sum_sizes τ_perm hτ
      let g_tw : Fin n → G := fun t => x.vec (canonPerm Λ.sizes Λ.sum_sizes c' t)
      let v_c : Fin (fiberRep irrG irrSym Λ).dim → k :=
        fun f => v ((finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim).symm (c_idx, f))
      (fiberRep irrG irrSym Λ).act (g_tw, τ_blk) (permFiber irrG irrSym Λ τ_perm hτ v_c) p.2
  act_add x u v := by
    funext idx
    dsimp [vAdd]
    set p := finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim idx
    set c' := coloringEnum Λ.sizes n p.1
    set c := actColor x.perm⁻¹ c'
    set c_idx := (coloringEnum Λ.sizes n).symm c
    set τ_perm := (canonPerm Λ.sizes Λ.sum_sizes c')⁻¹ * x.perm * canonPerm Λ.sizes Λ.sum_sizes c
    set hτ := cocycle_preserves_base Λ.sizes Λ.sum_sizes x.perm c'
    set τ_blk := extractBlockPerm Λ.sizes Λ.sum_sizes τ_perm hτ
    set g_tw : Fin n → G := fun t => x.vec (canonPerm Λ.sizes Λ.sum_sizes c' t)
    have hpf : permFiber irrG irrSym Λ τ_perm hτ (fun f =>
        u ((finProdEquiv _ _).symm (c_idx, f)) + v ((finProdEquiv _ _).symm (c_idx, f))) =
      vAdd (permFiber irrG irrSym Λ τ_perm hτ (fun f => u ((finProdEquiv _ _).symm (c_idx, f))))
           (permFiber irrG irrSym Λ τ_perm hτ (fun f => v ((finProdEquiv _ _).symm (c_idx, f)))) := rfl
    rw [hpf, (fiberRep irrG irrSym Λ).act_add]
    rfl
  act_smul x a v := by
    funext idx
    dsimp [vSmul]
    set p := finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim idx
    set c' := coloringEnum Λ.sizes n p.1
    set c := actColor x.perm⁻¹ c'
    set c_idx := (coloringEnum Λ.sizes n).symm c
    set τ_perm := (canonPerm Λ.sizes Λ.sum_sizes c')⁻¹ * x.perm * canonPerm Λ.sizes Λ.sum_sizes c
    set hτ := cocycle_preserves_base Λ.sizes Λ.sum_sizes x.perm c'
    have hpf : permFiber irrG irrSym Λ τ_perm hτ (fun f =>
        a * v ((finProdEquiv _ _).symm (c_idx, f))) =
      vSmul a (permFiber irrG irrSym Λ τ_perm hτ (fun f => v ((finProdEquiv _ _).symm (c_idx, f)))) := rfl
    rw [hpf, (fiberRep irrG irrSym Λ).act_smul]
    rfl
  act_one v := by
    funext idx
    set p := finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim idx
    set c' := coloringEnum Λ.sizes n p.1
    have hc : actColor (1 : Equiv.Perm (Fin n))⁻¹ c' = c' := by rw [inv_one, actColor_one]
    have hτ1 : (canonPerm Λ.sizes Λ.sum_sizes c')⁻¹ * (1 : Equiv.Perm (Fin n)) *
        canonPerm Λ.sizes Λ.sum_sizes (actColor (1 : Equiv.Perm (Fin n))⁻¹ c') = 1 := by
      rw [hc, mul_one, inv_mul_cancel]
    have hblk1 : extractBlockPerm Λ.sizes Λ.sum_sizes
        ((canonPerm Λ.sizes Λ.sum_sizes c')⁻¹ * (1 : Equiv.Perm (Fin n)) *
          canonPerm Λ.sizes Λ.sum_sizes (actColor (1 : Equiv.Perm (Fin n))⁻¹ c'))
        (cocycle_preserves_base Λ.sizes Λ.sum_sizes 1 c') = 1 := by
      have hcongr : ∀ (σ1 σ2 : Equiv.Perm (Fin n)) (h1 h2), σ1 = σ2 →
          extractBlockPerm Λ.sizes Λ.sum_sizes σ1 h1 = extractBlockPerm Λ.sizes Λ.sum_sizes σ2 h2 := by
        intro σ1 σ2 h1 h2 heq; subst heq; rfl
      rw [hcongr _ _ _ (by rw [← blockPerm_one Λ.sizes Λ.sum_sizes]; exact blockPerm_color _ _ 1) hτ1]
      have hbp1 : (1 : Equiv.Perm (Fin n)) = blockPerm Λ.sizes Λ.sum_sizes 1 := (blockPerm_one _ _).symm
      rw [hcongr _ _ _ (blockPerm_color Λ.sizes Λ.sum_sizes 1) hbp1]
      exact extract_blockPerm _ _ 1 _
    have hg1 : (fun t : Fin n => ((1 : WreathProd G n).vec) (canonPerm Λ.sizes Λ.sum_sizes c' t)) = 1 := rfl
    have hpf1 : ∀ w, permFiber irrG irrSym Λ
        ((canonPerm Λ.sizes Λ.sum_sizes c')⁻¹ * (1 : Equiv.Perm (Fin n)) *
          canonPerm Λ.sizes Λ.sum_sizes (actColor (1 : Equiv.Perm (Fin n))⁻¹ c'))
        (cocycle_preserves_base Λ.sizes Λ.sum_sizes 1 c') w = w := by
      intro w
      have hcongr : ∀ (σ1 σ2 : Equiv.Perm (Fin n)) (h1 h2), σ1 = σ2 →
          permFiber irrG irrSym Λ σ1 h1 w = permFiber irrG irrSym Λ σ2 h2 w := by
        intro σ1 σ2 h1 h2 heq; subst heq; rfl
      rw [hcongr _ 1 _ (fun _ => rfl) hτ1]
      funext f; dsimp [permFiber]
      have hidx1 := permBaseGIdx_one irrG Λ (fun _ => rfl)
      rw [hidx1]
      exact congrArg w ((finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim).symm_apply_apply f)
    change (fiberRep irrG irrSym Λ).act
      (fun t : Fin n => ((1 : WreathProd G n).vec) (canonPerm Λ.sizes Λ.sum_sizes c' t),
       extractBlockPerm Λ.sizes Λ.sum_sizes
        ((canonPerm Λ.sizes Λ.sum_sizes c')⁻¹ * (1 : Equiv.Perm (Fin n)) *
          canonPerm Λ.sizes Λ.sum_sizes (actColor (1 : Equiv.Perm (Fin n))⁻¹ c'))
        (cocycle_preserves_base Λ.sizes Λ.sum_sizes 1 c'))
      (permFiber irrG irrSym Λ
        ((canonPerm Λ.sizes Λ.sum_sizes c')⁻¹ * (1 : Equiv.Perm (Fin n)) *
          canonPerm Λ.sizes Λ.sum_sizes (actColor (1 : Equiv.Perm (Fin n))⁻¹ c'))
        (cocycle_preserves_base Λ.sizes Λ.sum_sizes 1 c')
        (fun f => v ((finProdEquiv _ _).symm ((coloringEnum Λ.sizes n).symm (actColor (1 : Equiv.Perm (Fin n))⁻¹ c'), f)))) p.2 = v idx
    rw [hg1, hblk1, hpf1]
    have hact1 : (fiberRep irrG irrSym Λ).act (1, 1) = fun w => w :=
      funext (fiberRep irrG irrSym Λ).act_one
    rw [hact1]
    change v ((finProdEquiv _ _).symm ((coloringEnum Λ.sizes n).symm (actColor (1 : Equiv.Perm (Fin n))⁻¹ c'), p.2)) = v idx
    rw [hc, Equiv.symm_apply_apply]
    exact congrArg v ((finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim).symm_apply_apply idx)
  act_mul x y v := by
    funext idx
    set p := finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim idx
    set c' := coloringEnum Λ.sizes n p.1
    set c1 := actColor x.perm⁻¹ c'
    set c2 := actColor y.perm⁻¹ c1
    have hc12 : actColor (x.perm * y.perm)⁻¹ c' = c2 := by
      rw [mul_inv_rev, actColor_mul]
    set τ1 := (canonPerm Λ.sizes Λ.sum_sizes c')⁻¹ * x.perm * canonPerm Λ.sizes Λ.sum_sizes c1
    set τ2 := (canonPerm Λ.sizes Λ.sum_sizes c1)⁻¹ * y.perm * canonPerm Λ.sizes Λ.sum_sizes c2
    set τ12 := (canonPerm Λ.sizes Λ.sum_sizes c')⁻¹ * (x.perm * y.perm) * canonPerm Λ.sizes Λ.sum_sizes (actColor (x.perm * y.perm)⁻¹ c')
    have hτ12 : τ12 = τ1 * τ2 := by
      dsimp [τ12, τ1, τ2]
      rw [hc12]
      simp only [mul_assoc]
      congr 1; congr 1
      rw [← mul_assoc (canonPerm Λ.sizes Λ.sum_sizes c1), mul_inv_cancel, one_mul]
    have hτ1 := cocycle_preserves_base Λ.sizes Λ.sum_sizes x.perm c'
    have hτ2 := cocycle_preserves_base Λ.sizes Λ.sum_sizes y.perm c1
    have hτ12_pres := cocycle_preserves_base Λ.sizes Λ.sum_sizes (x.perm * y.perm) c'
    -- Block permutations multiply
    have hblk12 : extractBlockPerm Λ.sizes Λ.sum_sizes τ12 hτ12_pres =
        extractBlockPerm Λ.sizes Λ.sum_sizes τ1 hτ1 * extractBlockPerm Λ.sizes Λ.sum_sizes τ2 hτ2 := by
      have hbp : blockPerm Λ.sizes Λ.sum_sizes
          (extractBlockPerm Λ.sizes Λ.sum_sizes τ1 hτ1 * extractBlockPerm Λ.sizes Λ.sum_sizes τ2 hτ2) = τ12 := by
        rw [blockPerm_mul, blockPerm_extract, blockPerm_extract, hτ12]
      have hcongr : ∀ (σ1 σ2 : Equiv.Perm (Fin n)) (h1 h2), σ1 = σ2 →
          extractBlockPerm Λ.sizes Λ.sum_sizes σ1 h1 = extractBlockPerm Λ.sizes Λ.sum_sizes σ2 h2 := by
        intro σ1 σ2 h1 h2 heq; subst heq; rfl
      rw [hcongr _ _ _ (blockPerm_color _ _ _) hbp.symm]
      exact extract_blockPerm _ _ _ _
    -- Twisted G^n elements multiply with τ1⁻¹ shift
    have hg12 : (fun t : Fin n => (x * y).vec (canonPerm Λ.sizes Λ.sum_sizes c' t)) =
        (fun t : Fin n => x.vec (canonPerm Λ.sizes Λ.sum_sizes c' t)) *
        (fun t : Fin n => y.vec (canonPerm Λ.sizes Λ.sum_sizes c1 (τ1.symm t))) := by
      funext t
      change x.vec (canonPerm Λ.sizes Λ.sum_sizes c' t) *
          y.vec (x.perm⁻¹ (canonPerm Λ.sizes Λ.sum_sizes c' t)) =
        x.vec (canonPerm Λ.sizes Λ.sum_sizes c' t) *
          y.vec (canonPerm Λ.sizes Λ.sum_sizes c1 (τ1⁻¹ t))
      congr 2
      change x.perm⁻¹ (canonPerm Λ.sizes Λ.sum_sizes c' t) =
        (canonPerm Λ.sizes Λ.sum_sizes c1 * τ1⁻¹) t
      have hinv : canonPerm Λ.sizes Λ.sum_sizes c1 * τ1⁻¹ = x.perm⁻¹ * canonPerm Λ.sizes Λ.sum_sizes c' := by
        dsimp [τ1]
        rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [hinv]; rfl
    -- permFiber composition
    have hpf12 : ∀ w, permFiber irrG irrSym Λ τ12 hτ12_pres w =
        permFiber irrG irrSym Λ τ1 hτ1 (permFiber irrG irrSym Λ τ2 hτ2 w) := by
      intro w
      have hcongr : ∀ (σ1 σ2 : Equiv.Perm (Fin n)) (h1 h2), σ1 = σ2 →
          permFiber irrG irrSym Λ σ1 h1 w = permFiber irrG irrSym Λ σ2 h2 w := by
        intro σ1 σ2 h1 h2 heq; subst heq; rfl
      have hτ12' : ∀ t, (baseColor Λ.sizes Λ.sum_sizes).val ((τ1 * τ2) t) = (baseColor Λ.sizes Λ.sum_sizes).val t :=
        fun t => (hτ1 (τ2 t)).trans (hτ2 t)
      rw [hcongr _ _ _ hτ12' hτ12]
      funext f; dsimp [permFiber]
      rw [Equiv.apply_symm_apply, permBaseGIdx_mul irrG Λ τ1 τ2 hτ1 hτ2 hτ12']
      rfl
    -- Now assemble RHS = LHS
    change (fiberRep irrG irrSym Λ).act
        (fun t => (x * y).vec (canonPerm Λ.sizes Λ.sum_sizes c' t),
         extractBlockPerm Λ.sizes Λ.sum_sizes τ12 hτ12_pres)
        (permFiber irrG irrSym Λ τ12 hτ12_pres
          (fun f => v ((finProdEquiv _ _).symm ((coloringEnum Λ.sizes n).symm (actColor (x.perm * y.perm)⁻¹ c'), f)))) p.2 =
      (fiberRep irrG irrSym Λ).act
        (fun t => x.vec (canonPerm Λ.sizes Λ.sum_sizes c' t),
         extractBlockPerm Λ.sizes Λ.sum_sizes τ1 hτ1)
        (permFiber irrG irrSym Λ τ1 hτ1
          (fun f =>
            let p1 := finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim
              ((finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim).symm ((coloringEnum Λ.sizes n).symm c1, f))
            let c1' := coloringEnum Λ.sizes n p1.1
            let c2' := actColor y.perm⁻¹ c1'
            let τ2' := (canonPerm Λ.sizes Λ.sum_sizes c1')⁻¹ * y.perm * canonPerm Λ.sizes Λ.sum_sizes c2'
            let hτ2' := cocycle_preserves_base Λ.sizes Λ.sum_sizes y.perm c1'
            (fiberRep irrG irrSym Λ).act
              (fun t => y.vec (canonPerm Λ.sizes Λ.sum_sizes c1' t),
               extractBlockPerm Λ.sizes Λ.sum_sizes τ2' hτ2')
              (permFiber irrG irrSym Λ τ2' hτ2'
                (fun f2 => v ((finProdEquiv _ _).symm ((coloringEnum Λ.sizes n).symm c2', f2)))) p1.2)) p.2
    have hinner : (fun f =>
        let p1 := finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim
          ((finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim).symm ((coloringEnum Λ.sizes n).symm c1, f))
        let c1' := coloringEnum Λ.sizes n p1.1
        let c2' := actColor y.perm⁻¹ c1'
        let τ2' := (canonPerm Λ.sizes Λ.sum_sizes c1')⁻¹ * y.perm * canonPerm Λ.sizes Λ.sum_sizes c2'
        let hτ2' := cocycle_preserves_base Λ.sizes Λ.sum_sizes y.perm c1'
        (fiberRep irrG irrSym Λ).act
          (fun t => y.vec (canonPerm Λ.sizes Λ.sum_sizes c1' t),
           extractBlockPerm Λ.sizes Λ.sum_sizes τ2' hτ2')
          (permFiber irrG irrSym Λ τ2' hτ2'
            (fun f2 => v ((finProdEquiv _ _).symm ((coloringEnum Λ.sizes n).symm c2', f2)))) p1.2) =
      (fiberRep irrG irrSym Λ).act
        (fun t => y.vec (canonPerm Λ.sizes Λ.sum_sizes c1 t),
         extractBlockPerm Λ.sizes Λ.sum_sizes τ2 hτ2)
        (permFiber irrG irrSym Λ τ2 hτ2
          (fun f2 => v ((finProdEquiv _ _).symm ((coloringEnum Λ.sizes n).symm c2, f2)))) := by
      funext f
      have hcongr_c : ∀ (ca cb : Coloring Λ.sizes n) (h : ca = cb) (fa fb : Fin (fiberRep irrG irrSym Λ).dim),
          fa = fb →
          (fiberRep irrG irrSym Λ).act
            (fun t => y.vec (canonPerm Λ.sizes Λ.sum_sizes ca t),
             extractBlockPerm Λ.sizes Λ.sum_sizes
               ((canonPerm Λ.sizes Λ.sum_sizes ca)⁻¹ * y.perm * canonPerm Λ.sizes Λ.sum_sizes (actColor y.perm⁻¹ ca))
               (cocycle_preserves_base Λ.sizes Λ.sum_sizes y.perm ca))
            (permFiber irrG irrSym Λ
               ((canonPerm Λ.sizes Λ.sum_sizes ca)⁻¹ * y.perm * canonPerm Λ.sizes Λ.sum_sizes (actColor y.perm⁻¹ ca))
               (cocycle_preserves_base Λ.sizes Λ.sum_sizes y.perm ca)
              (fun f2 => v ((finProdEquiv _ _).symm ((coloringEnum Λ.sizes n).symm (actColor y.perm⁻¹ ca), f2)))) fa =
          (fiberRep irrG irrSym Λ).act
            (fun t => y.vec (canonPerm Λ.sizes Λ.sum_sizes cb t),
             extractBlockPerm Λ.sizes Λ.sum_sizes
               ((canonPerm Λ.sizes Λ.sum_sizes cb)⁻¹ * y.perm * canonPerm Λ.sizes Λ.sum_sizes (actColor y.perm⁻¹ cb))
               (cocycle_preserves_base Λ.sizes Λ.sum_sizes y.perm cb))
            (permFiber irrG irrSym Λ
               ((canonPerm Λ.sizes Λ.sum_sizes cb)⁻¹ * y.perm * canonPerm Λ.sizes Λ.sum_sizes (actColor y.perm⁻¹ cb))
               (cocycle_preserves_base Λ.sizes Λ.sum_sizes y.perm cb)
              (fun f2 => v ((finProdEquiv _ _).symm ((coloringEnum Λ.sizes n).symm (actColor y.perm⁻¹ cb), f2)))) fb := by
        intro ca cb h fa fb hf; subst h; subst hf; rfl
      refine hcongr_c _ c1 ?_ _ f ?_
      · rw [Equiv.apply_symm_apply]; exact Equiv.apply_symm_apply _ _
      · rw [Equiv.apply_symm_apply]
    rw [hinner, permFiber_comm_act, ← (fiberRep irrG irrSym Λ).act_mul, ← hpf12]
    have hpair : ((fun t => x.vec (canonPerm Λ.sizes Λ.sum_sizes c' t),
        extractBlockPerm Λ.sizes Λ.sum_sizes τ1 hτ1) *
      (fun t => y.vec (canonPerm Λ.sizes Λ.sum_sizes c1 (τ1.symm t)),
        extractBlockPerm Λ.sizes Λ.sum_sizes τ2 hτ2)) =
      (fun t => (x * y).vec (canonPerm Λ.sizes Λ.sum_sizes c' t),
        extractBlockPerm Λ.sizes Λ.sum_sizes τ12 hτ12_pres) := by
      apply Prod.ext
      · exact hg12.symm
      · exact hblk12.symm
    rw [hpair, hc12]

/-- Multinomial dimension formula for `wreathIrrep`. -/
private theorem wreathIrrep_dim (irrG : Fin r → FinRep G k)
    (irrSym : ∀ (m : Nat), Partition m → FinRep (Equiv.Perm (Fin m)) k)
    (Λ : Multipartition r n) :
    (wreathIrrep irrG irrSym Λ).dim * natFinProd (fun i => natFact (Λ.sizes i)) =
      natFact n * natFinProd (fun i =>
        (irrG i).dim ^ (Λ.sizes i) * (irrSym (Λ.sizes i) (Λ.diags i)).dim) := by
  change (numColorings Λ.sizes n * ((baseGRep irrG Λ).dim * (baseSRep irrSym Λ).dim)) *
      natFinProd (fun i => natFact (Λ.sizes i)) = _
  rw [baseGRep_dim, baseSRep_dim, ← natFinProd_mul]
  rw [Nat.mul_right_comm, numColorings_mul_fact Λ.sizes Λ.sum_sizes]

end WreathIrrep

section SchurIntertwiner

private instance instGroupUnit : Group Unit where
  one := ()
  mul _ _ := ()
  inv _ := ()
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel _ := rfl

variable {G : Type} [Group G] {k : Type} [Field k] {r n : Nat}

/-- Embed a fiber vector into coloring summand `c_idx` of `wreathIrrep`. -/
private def embedColor (irrG : Fin r → FinRep G k)
    (irrSym : ∀ (m : Nat), Partition m → FinRep (Equiv.Perm (Fin m)) k)
    (Λ : Multipartition r n) (c_idx : Fin (numColorings Λ.sizes n))
    (w : Fin (fiberRep irrG irrSym Λ).dim → k) :
    Fin (wreathIrrep irrG irrSym Λ).dim → k :=
  fun idx =>
    let p := finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim idx
    if p.1 = c_idx then w p.2 else 0

/-- Extract the fiber slice at coloring `c_idx` of a vector in `wreathIrrep`. -/
private def sliceColor (irrG : Fin r → FinRep G k)
    (irrSym : ∀ (m : Nat), Partition m → FinRep (Equiv.Perm (Fin m)) k)
    (Λ : Multipartition r n) (c_idx : Fin (numColorings Λ.sizes n))
    (v : Fin (wreathIrrep irrG irrSym Λ).dim → k) :
    Fin (fiberRep irrG irrSym Λ).dim → k :=
  fun f => v ((finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim).symm (c_idx, f))

private theorem wreathIrrep_decomp (irrG : Fin r → FinRep G k)
    (irrSym : ∀ (m : Nat), Partition m → FinRep (Equiv.Perm (Fin m)) k)
    (Λ : Multipartition r n) (v : Fin (wreathIrrep irrG irrSym Λ).dim → k) :
    v = vFinSum (fun c_idx : Fin (numColorings Λ.sizes n) =>
      embedColor irrG irrSym Λ c_idx (sliceColor irrG irrSym Λ c_idx v)) := by
  funext idx
  rw [vFinSum_apply]
  set p := finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim idx
  have hfn : (fun c_idx : Fin (numColorings Λ.sizes n) =>
      embedColor irrG irrSym Λ c_idx (sliceColor irrG irrSym Λ c_idx v) idx) =
      fun c_idx : Fin (numColorings Λ.sizes n) => if c_idx = p.1 then v idx else 0 := by
    funext c_idx
    dsimp [embedColor, sliceColor]
    by_cases h : c_idx = p.1
    · subst h
      rw [if_pos rfl, if_pos rfl]
      exact congrArg v ((finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim).symm_apply_apply idx)
    · rw [if_neg (Ne.symm h), if_neg h]
  rw [hfn, kFinSum_ite_eq]

/-- Action of `⟨g, 1⟩` on a single coloring summand `c_idx`. -/
private theorem wreathIrrep_act_vec (irrG : Fin r → FinRep G k)
    (irrSym : ∀ (m : Nat), Partition m → FinRep (Equiv.Perm (Fin m)) k)
    (Λ : Multipartition r n) (g : Fin n → G) (v : Fin (wreathIrrep irrG irrSym Λ).dim → k)
    (c_idx : Fin (numColorings Λ.sizes n)) :
    sliceColor irrG irrSym Λ c_idx ((wreathIrrep irrG irrSym Λ).act ⟨g, 1⟩ v) =
    (fiberRep irrG irrSym Λ).act
      (fun t => g (canonPerm Λ.sizes Λ.sum_sizes (coloringEnum Λ.sizes n c_idx) t), 1)
      (sliceColor irrG irrSym Λ c_idx v) := by
  funext f
  set c' := coloringEnum Λ.sizes n c_idx
  have hc : actColor (1 : Equiv.Perm (Fin n))⁻¹ c' = c' := by rw [inv_one, actColor_one]
  have hτ1 : (canonPerm Λ.sizes Λ.sum_sizes c')⁻¹ * (1 : Equiv.Perm (Fin n)) *
      canonPerm Λ.sizes Λ.sum_sizes (actColor (1 : Equiv.Perm (Fin n))⁻¹ c') = 1 := by
    rw [hc, mul_one, inv_mul_cancel]
  have hblk1 : extractBlockPerm Λ.sizes Λ.sum_sizes
      ((canonPerm Λ.sizes Λ.sum_sizes c')⁻¹ * (1 : Equiv.Perm (Fin n)) *
        canonPerm Λ.sizes Λ.sum_sizes (actColor (1 : Equiv.Perm (Fin n))⁻¹ c'))
      (cocycle_preserves_base Λ.sizes Λ.sum_sizes 1 c') = 1 := by
    have hcongr : ∀ (σ1 σ2 : Equiv.Perm (Fin n)) (h1 h2), σ1 = σ2 →
        extractBlockPerm Λ.sizes Λ.sum_sizes σ1 h1 = extractBlockPerm Λ.sizes Λ.sum_sizes σ2 h2 := by
      intro σ1 σ2 h1 h2 heq; subst heq; rfl
    have hbp1 : (1 : Equiv.Perm (Fin n)) = blockPerm Λ.sizes Λ.sum_sizes 1 := (blockPerm_one _ _).symm
    rw [hcongr _ (blockPerm Λ.sizes Λ.sum_sizes 1) _ (blockPerm_color Λ.sizes Λ.sum_sizes 1) (hτ1.trans hbp1)]
    exact extract_blockPerm _ _ 1 _
  have hpf1 : ∀ w, permFiber irrG irrSym Λ
      ((canonPerm Λ.sizes Λ.sum_sizes c')⁻¹ * (1 : Equiv.Perm (Fin n)) *
        canonPerm Λ.sizes Λ.sum_sizes (actColor (1 : Equiv.Perm (Fin n))⁻¹ c'))
      (cocycle_preserves_base Λ.sizes Λ.sum_sizes 1 c') w = w := by
    intro w
    have hcongr : ∀ (σ1 σ2 : Equiv.Perm (Fin n)) (h1 h2), σ1 = σ2 →
        permFiber irrG irrSym Λ σ1 h1 w = permFiber irrG irrSym Λ σ2 h2 w := by
      intro σ1 σ2 h1 h2 heq; subst heq; rfl
    rw [hcongr _ 1 _ (fun _ => rfl) hτ1]
    funext x; dsimp [permFiber]
    have hidx1 := permBaseGIdx_one irrG Λ (fun _ => rfl)
    rw [hidx1]
    exact congrArg w ((finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim).symm_apply_apply x)
  dsimp [sliceColor, wreathIrrep]
  have hp : finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim
      ((finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim).symm (c_idx, f)) = (c_idx, f) :=
    Equiv.apply_symm_apply _ _
  -- Rewrite the pair `p` to `(c_idx, f)` via congruence
  have hcongr_p : ∀ (p1 p2 : Fin (numColorings Λ.sizes n) × Fin (fiberRep irrG irrSym Λ).dim), p1 = p2 →
      (fiberRep irrG irrSym Λ).act
        (fun t => g (canonPerm Λ.sizes Λ.sum_sizes (coloringEnum Λ.sizes n p1.1) t),
         extractBlockPerm Λ.sizes Λ.sum_sizes
           ((canonPerm Λ.sizes Λ.sum_sizes (coloringEnum Λ.sizes n p1.1))⁻¹ * 1 *
             canonPerm Λ.sizes Λ.sum_sizes (actColor (1 : Equiv.Perm (Fin n))⁻¹ (coloringEnum Λ.sizes n p1.1)))
           (cocycle_preserves_base Λ.sizes Λ.sum_sizes 1 (coloringEnum Λ.sizes n p1.1)))
        (permFiber irrG irrSym Λ
           ((canonPerm Λ.sizes Λ.sum_sizes (coloringEnum Λ.sizes n p1.1))⁻¹ * 1 *
             canonPerm Λ.sizes Λ.sum_sizes (actColor (1 : Equiv.Perm (Fin n))⁻¹ (coloringEnum Λ.sizes n p1.1)))
           (cocycle_preserves_base Λ.sizes Λ.sum_sizes 1 (coloringEnum Λ.sizes n p1.1))
          (fun x => v ((finProdEquiv _ _).symm ((coloringEnum Λ.sizes n).symm (actColor (1 : Equiv.Perm (Fin n))⁻¹ (coloringEnum Λ.sizes n p1.1)), x)))) p1.2 =
      (fiberRep irrG irrSym Λ).act
        (fun t => g (canonPerm Λ.sizes Λ.sum_sizes (coloringEnum Λ.sizes n p2.1) t),
         extractBlockPerm Λ.sizes Λ.sum_sizes
           ((canonPerm Λ.sizes Λ.sum_sizes (coloringEnum Λ.sizes n p2.1))⁻¹ * 1 *
             canonPerm Λ.sizes Λ.sum_sizes (actColor (1 : Equiv.Perm (Fin n))⁻¹ (coloringEnum Λ.sizes n p2.1)))
           (cocycle_preserves_base Λ.sizes Λ.sum_sizes 1 (coloringEnum Λ.sizes n p2.1)))
        (permFiber irrG irrSym Λ
           ((canonPerm Λ.sizes Λ.sum_sizes (coloringEnum Λ.sizes n p2.1))⁻¹ * 1 *
             canonPerm Λ.sizes Λ.sum_sizes (actColor (1 : Equiv.Perm (Fin n))⁻¹ (coloringEnum Λ.sizes n p2.1)))
           (cocycle_preserves_base Λ.sizes Λ.sum_sizes 1 (coloringEnum Λ.sizes n p2.1))
          (fun x => v ((finProdEquiv _ _).symm ((coloringEnum Λ.sizes n).symm (actColor (1 : Equiv.Perm (Fin n))⁻¹ (coloringEnum Λ.sizes n p2.1)), x)))) p2.2 := by
    intro p1 p2 heq; subst heq; rfl
  refine (hcongr_p _ (c_idx, f) hp).trans ?_
  dsimp only
  rw [hblk1, hpf1, hc, Equiv.symm_apply_apply]
  rfl

/-- Action of `⟨1, canonPerm c⟩` sends `embedColor c0 w` directly to `embedColor c w`. -/
private theorem wreathIrrep_act_canonPerm (irrG : Fin r → FinRep G k)
    (irrSym : ∀ (m : Nat), Partition m → FinRep (Equiv.Perm (Fin m)) k)
    (Λ : Multipartition r n) (c_idx : Fin (numColorings Λ.sizes n))
    (w : Fin (fiberRep irrG irrSym Λ).dim → k) :
    (wreathIrrep irrG irrSym Λ).act
      ⟨fun _ => 1, canonPerm Λ.sizes Λ.sum_sizes (coloringEnum Λ.sizes n c_idx)⟩
      (embedColor irrG irrSym Λ ((coloringEnum Λ.sizes n).symm (baseColor Λ.sizes Λ.sum_sizes)) w) =
    embedColor irrG irrSym Λ c_idx w := by
  funext idx
  set p := finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim idx
  set c := coloringEnum Λ.sizes n c_idx
  set c' := coloringEnum Λ.sizes n p.1
  set c0 := baseColor Λ.sizes Λ.sum_sizes
  set c0_idx := (coloringEnum Λ.sizes n).symm c0
  have hact_c : actColor (canonPerm Λ.sizes Λ.sum_sizes c)⁻¹ c = c0 := by
    apply Subtype.ext; funext t
    change c.val (((canonPerm Λ.sizes Λ.sum_sizes c)⁻¹)⁻¹ t) = c0.val t
    rw [inv_inv]
    exact canonPerm_color Λ.sizes Λ.sum_sizes c t
  by_cases hp1 : p.1 = c_idx
  · have hc' : c' = c := by dsimp [c', c]; rw [hp1]
    have hact_c' : actColor (canonPerm Λ.sizes Λ.sum_sizes c)⁻¹ c' = c0 := by rw [hc', hact_c]
    have hτ1 : (canonPerm Λ.sizes Λ.sum_sizes c')⁻¹ * canonPerm Λ.sizes Λ.sum_sizes c *
        canonPerm Λ.sizes Λ.sum_sizes (actColor (canonPerm Λ.sizes Λ.sum_sizes c)⁻¹ c') = 1 := by
      rw [hc', hact_c, canonPerm_base, mul_one, inv_mul_cancel]
    have hblk1 : extractBlockPerm Λ.sizes Λ.sum_sizes
        ((canonPerm Λ.sizes Λ.sum_sizes c')⁻¹ * canonPerm Λ.sizes Λ.sum_sizes c *
          canonPerm Λ.sizes Λ.sum_sizes (actColor (canonPerm Λ.sizes Λ.sum_sizes c)⁻¹ c'))
        (cocycle_preserves_base Λ.sizes Λ.sum_sizes (canonPerm Λ.sizes Λ.sum_sizes c) c') = 1 := by
      have hcongr : ∀ (σ1 σ2 : Equiv.Perm (Fin n)) (h1 h2), σ1 = σ2 →
          extractBlockPerm Λ.sizes Λ.sum_sizes σ1 h1 = extractBlockPerm Λ.sizes Λ.sum_sizes σ2 h2 := by
        intro σ1 σ2 h1 h2 heq; subst heq; rfl
      have hbp1 : (1 : Equiv.Perm (Fin n)) = blockPerm Λ.sizes Λ.sum_sizes 1 := (blockPerm_one _ _).symm
      rw [hcongr _ (blockPerm Λ.sizes Λ.sum_sizes 1) _ (blockPerm_color Λ.sizes Λ.sum_sizes 1) (hτ1.trans hbp1)]
      exact extract_blockPerm _ _ 1 _
    have hpf1 : ∀ u, permFiber irrG irrSym Λ
        ((canonPerm Λ.sizes Λ.sum_sizes c')⁻¹ * canonPerm Λ.sizes Λ.sum_sizes c *
          canonPerm Λ.sizes Λ.sum_sizes (actColor (canonPerm Λ.sizes Λ.sum_sizes c)⁻¹ c'))
        (cocycle_preserves_base Λ.sizes Λ.sum_sizes (canonPerm Λ.sizes Λ.sum_sizes c) c') u = u := by
      intro u
      have hcongr : ∀ (σ1 σ2 : Equiv.Perm (Fin n)) (h1 h2), σ1 = σ2 →
          permFiber irrG irrSym Λ σ1 h1 u = permFiber irrG irrSym Λ σ2 h2 u := by
        intro σ1 σ2 h1 h2 heq; subst heq; rfl
      rw [hcongr _ 1 _ (fun _ => rfl) hτ1]
      funext x; dsimp [permFiber]
      have hidx1 := permBaseGIdx_one irrG Λ (fun _ => rfl)
      rw [hidx1]
      exact congrArg u ((finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim).symm_apply_apply x)
    have hslice : (fun f => embedColor irrG irrSym Λ c0_idx w
        ((finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim).symm
          ((coloringEnum Λ.sizes n).symm (actColor (canonPerm Λ.sizes Λ.sum_sizes c)⁻¹ c'), f))) = w := by
      funext f
      dsimp [embedColor]
      rw [Equiv.apply_symm_apply, hact_c', if_pos rfl]
    change (fiberRep irrG irrSym Λ).act (1, _) (permFiber _ _ _ _ _ _) p.2 = embedColor irrG irrSym Λ c_idx w idx
    rw [hblk1, hpf1, hslice]
    have hact1 : (fiberRep irrG irrSym Λ).act (1, 1) w = w := (fiberRep irrG irrSym Λ).act_one w
    rw [hact1]
    dsimp [embedColor]
    rw [if_pos hp1]
  · have hne : actColor (canonPerm Λ.sizes Λ.sum_sizes c)⁻¹ c' ≠ c0 := by
      intro heq
      apply hp1
      have hc'c : c' = c := by
        have h1 := congrArg (actColor (canonPerm Λ.sizes Λ.sum_sizes c)) (heq.trans hact_c.symm)
        rw [← actColor_mul, ← actColor_mul, mul_inv_cancel, actColor_one, actColor_one] at h1
        exact h1
      exact (coloringEnum Λ.sizes n).injective hc'c
    have hne_idx : (coloringEnum Λ.sizes n).symm (actColor (canonPerm Λ.sizes Λ.sum_sizes c)⁻¹ c') ≠ c0_idx :=
      fun h => hne ((coloringEnum Λ.sizes n).symm.injective h)
    have hslice0 : (fun f => embedColor irrG irrSym Λ c0_idx w
        ((finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim).symm
          ((coloringEnum Λ.sizes n).symm (actColor (canonPerm Λ.sizes Λ.sum_sizes c)⁻¹ c'), f))) = vZero := by
      funext f
      dsimp [embedColor, vZero]
      rw [Equiv.apply_symm_apply, if_neg hne_idx]
    have hpf0 : ∀ (σ : Equiv.Perm (Fin n)) (hσ), permFiber irrG irrSym Λ σ hσ vZero = vZero :=
      fun _ _ => rfl
    change (fiberRep irrG irrSym Λ).act _ (permFiber _ _ _ _ _ _) p.2 = embedColor irrG irrSym Λ c_idx w idx
    rw [hslice0, hpf0]
    rw [linear_map_vZero ((fiberRep irrG irrSym Λ).act _) ((fiberRep irrG irrSym Λ).act_smul _)]
    dsimp [embedColor, vZero]
    rw [if_neg hp1]

/-- Isomorphism between `piTensorRep (irrG ∘ c)` and `baseGRep Λ` with twisted `G^n`-action `g ∘ canonPerm c`. -/
private def twistBaseGEquiv (irrG : Fin r → FinRep G k) (Λ : Multipartition r n)
    (c : Coloring Λ.sizes n) :
    Fin (piTensorRep (fun t : Fin n => irrG (c.val t))).dim ≃ Fin (baseGRep irrG Λ).dim :=
  let e1 := piTensorEquiv (fun t : Fin n => irrG (c.val t))
  let e2 := piTensorEquiv (fun t : Fin n => irrG ((baseColor Λ.sizes Λ.sum_sizes).val t))
  let σ := canonPerm Λ.sizes Λ.sum_sizes c
  have hcol : ∀ t : Fin n, c.val (σ t) = (baseColor Λ.sizes Λ.sum_sizes).val t :=
    canonPerm_color Λ.sizes Λ.sum_sizes c
  have hcol_inv : ∀ t : Fin n, (baseColor Λ.sizes Λ.sum_sizes).val (σ.symm t) = c.val t := by
    intro t
    have h := hcol (σ.symm t)
    rw [σ.apply_symm_apply] at h
    exact h.symm
  { toFun := fun a => e2.symm (fun t => Fin.cast (congrArg (fun i => (irrG i).dim) (hcol t)) (e1 a (σ t)))
    invFun := fun b => e1.symm (fun t => Fin.cast (congrArg (fun i => (irrG i).dim) (hcol_inv t)) (e2 b (σ.symm t)))
    left_inv := fun a => by
      dsimp only
      rw [e2.apply_symm_apply]
      have hfn : (fun t => Fin.cast (congrArg (fun i => (irrG i).dim) (hcol_inv t))
          (Fin.cast (congrArg (fun i => (irrG i).dim) (hcol (σ.symm t))) (e1 a (σ (σ.symm t))))) = e1 a := by
        funext t; apply Fin.ext
        change (e1 a (σ (σ.symm t))).val = (e1 a t).val
        rw [σ.apply_symm_apply]
      rw [hfn]; exact e1.symm_apply_apply a
    right_inv := fun b => by
      dsimp only
      rw [e1.apply_symm_apply]
      have hfn : (fun t => Fin.cast (congrArg (fun i => (irrG i).dim) (hcol t))
          (Fin.cast (congrArg (fun i => (irrG i).dim) (hcol_inv (σ t))) (e2 b (σ.symm (σ t))))) = e2 b := by
        funext t; apply Fin.ext
        change (e2 b (σ.symm (σ t))).val = (e2 b t).val
        rw [σ.symm_apply_apply]
      rw [hfn]; exact e2.symm_apply_apply b }

private theorem twistBaseGEquiv_act (irrG : Fin r → FinRep G k) (Λ : Multipartition r n)
    (c : Coloring Λ.sizes n) (g : Fin n → G)
    (u : Fin (piTensorRep (fun t : Fin n => irrG (c.val t))).dim → k)
    (b : Fin (baseGRep irrG Λ).dim) :
    (baseGRep irrG Λ).act (fun t => g (canonPerm Λ.sizes Λ.sum_sizes c t))
      (fun a => u ((twistBaseGEquiv irrG Λ c).symm a)) b =
    (piTensorRep (fun t : Fin n => irrG (c.val t))).act g u ((twistBaseGEquiv irrG Λ c).symm b) := by
  let tw := twistBaseGEquiv irrG Λ c
  rw [rep_act_expand (baseGRep irrG Λ), rep_act_expand (piTensorRep (fun t : Fin n => irrG (c.val t)))]
  have hperm := kFinSum_equiv tw
    (fun a => (baseGRep irrG Λ).act (fun t => g (canonPerm Λ.sizes Λ.sum_sizes c t)) (stdBasis a) b * u (tw.symm a))
  rw [← hperm]
  congr 1; funext a
  rw [tw.symm_apply_apply]
  congr 1
  have hp1 := piTensorRep_act_stdBasis (fun t : Fin n => irrG ((baseColor Λ.sizes Λ.sum_sizes).val t))
    (fun t => g (canonPerm Λ.sizes Λ.sum_sizes c t)) (tw a) b
  have hp2 := piTensorRep_act_stdBasis (fun t : Fin n => irrG (c.val t)) g a (tw.symm b)
  change (piTensorRep (fun t : Fin n => irrG ((baseColor Λ.sizes Λ.sum_sizes).val t))).act
      (fun t => g (canonPerm Λ.sizes Λ.sum_sizes c t)) (stdBasis (tw a)) b =
    (piTensorRep (fun t : Fin n => irrG (c.val t))).act g (stdBasis a) (tw.symm b)
  rw [hp1, hp2]
  have hprod := kFinProd_perm (canonPerm Λ.sizes Λ.sum_sizes c)
    (fun t : Fin n => (irrG (c.val t)).act (g t)
      (stdBasis (piTensorEquiv (fun s => irrG (c.val s)) a t))
      (piTensorEquiv (fun s => irrG (c.val s)) (tw.symm b) t))
  rw [← hprod]
  congr 1; funext t
  have ha_eq : piTensorEquiv (fun s => irrG ((baseColor Λ.sizes Λ.sum_sizes).val s)) (tw a) t =
      Fin.cast (congrArg (fun i => (irrG i).dim) (canonPerm_color Λ.sizes Λ.sum_sizes c t))
        (piTensorEquiv (fun s => irrG (c.val s)) a (canonPerm Λ.sizes Λ.sum_sizes c t)) :=
    congrFun ((piTensorEquiv (fun s => irrG ((baseColor Λ.sizes Λ.sum_sizes).val s))).apply_symm_apply _) t
  have hb_eq : piTensorEquiv (fun s => irrG (c.val s)) (tw.symm b) (canonPerm Λ.sizes Λ.sum_sizes c t) =
      Fin.cast (congrArg (fun i => (irrG i).dim) (canonPerm_color Λ.sizes Λ.sum_sizes c t)).symm
        (piTensorEquiv (fun s => irrG ((baseColor Λ.sizes Λ.sum_sizes).val s)) b t) := by
    have h0 : piTensorEquiv (fun s => irrG (c.val s)) (tw.symm b) =
        fun s => Fin.cast (congrArg (fun i => (irrG i).dim) (by
            have := canonPerm_color Λ.sizes Λ.sum_sizes c ((canonPerm Λ.sizes Λ.sum_sizes c).symm s)
            rw [(canonPerm Λ.sizes Λ.sum_sizes c).apply_symm_apply] at this
            exact this.symm))
          (piTensorEquiv (fun u => irrG ((baseColor Λ.sizes Λ.sum_sizes).val u)) b
            ((canonPerm Λ.sizes Λ.sum_sizes c).symm s)) :=
      (piTensorEquiv (fun s => irrG (c.val s))).apply_symm_apply _
    rw [congrFun h0 (canonPerm Λ.sizes Λ.sum_sizes c t)]
    apply Fin.ext
    change (piTensorEquiv (fun u => irrG ((baseColor Λ.sizes Λ.sum_sizes).val u)) b
      ((canonPerm Λ.sizes Λ.sum_sizes c).symm (canonPerm Λ.sizes Λ.sum_sizes c t))).val = _
    rw [(canonPerm Λ.sizes Λ.sum_sizes c).symm_apply_apply]
    rfl
  rw [ha_eq, hb_eq]
  have hcast_act : ∀ {i j : Fin r} (hij : i = j) (x : G) (u0 : Fin (irrG i).dim) (v0 : Fin (irrG j).dim),
      (irrG j).act x (stdBasis (Fin.cast (congrArg (fun a => (irrG a).dim) hij) u0)) v0 =
      (irrG i).act x (stdBasis u0) (Fin.cast (congrArg (fun a => (irrG a).dim) hij).symm v0) := by
    intro i j hij x u0 v0; subst hij; rfl
  exact hcast_act (canonPerm_color Λ.sizes Λ.sum_sizes c t) (g (canonPerm Λ.sizes Λ.sum_sizes c t)) _ _

/-- Block-diagonality: any `G ≀ S_n`-homomorphism `V^Λ -> V^Μ` vanishes between distinct colorings `c ≠ c'`. -/
private theorem wreathIrrep_hom_block_zero (irrG : Fin r → FinRep G k)
    (hirrG_ne : ∀ i j : Fin r, i ≠ j → ∀ (f : RepHom (irrG i) (irrG j)) v, f.toFun v = vZero)
    (irrSym : ∀ (m : Nat), Partition m → FinRep (Equiv.Perm (Fin m)) k)
    (Λ Μ : Multipartition r n)
    (F : RepHom (wreathIrrep irrG irrSym Λ) (wreathIrrep irrG irrSym Μ))
    (c_idx : Fin (numColorings Λ.sizes n)) (c'_idx : Fin (numColorings Μ.sizes n))
    (hne : (coloringEnum Λ.sizes n c_idx).val ≠ (coloringEnum Μ.sizes n c'_idx).val)
    (w : Fin (fiberRep irrG irrSym Λ).dim → k) :
    sliceColor irrG irrSym Μ c'_idx (F.toFun (embedColor irrG irrSym Λ c_idx w)) = vZero := by
  set c := coloringEnum Λ.sizes n c_idx
  set c' := coloringEnum Μ.sizes n c'_idx
  -- There exists a coordinate t0 where c.val t0 ≠ c'.val t0
  have hex : ∃ t0 : Fin n, c.val t0 ≠ c'.val t0 := by
    by_contra hall
    apply hne; funext t
    by_contra ht
    exact hall ⟨t, ht⟩
  rcases hex with ⟨t0, ht0⟩
  let R1 := piTensorRep (fun t : Fin n => irrG (c.val t))
  let R2 := piTensorRep (fun t : Fin n => irrG (c'.val t))
  let S1 := trivRepDim Unit k (baseSRep irrSym Λ).dim
  let S2 := trivRepDim Unit k (baseSRep irrSym Μ).dim
  let tw1 := twistBaseGEquiv irrG Λ c
  let tw2 := twistBaseGEquiv irrG Μ c'
  let e1 : Fin (tensorRep R1 S1).dim ≃ Fin (fiberRep irrG irrSym Λ).dim :=
    (finProdEquiv R1.dim S1.dim).trans
      ((Equiv.prodCongr tw1 (Equiv.refl _)).trans (finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim).symm)
  let e2 : Fin (fiberRep irrG irrSym Μ).dim ≃ Fin (tensorRep R2 S2).dim :=
    (finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim).trans
      ((Equiv.prodCongr tw2.symm (Equiv.refl _)).trans (finProdEquiv R2.dim S2.dim).symm)
  have hact1 : ∀ (g : Fin n → G) (u : Fin (tensorRep R1 S1).dim → k) (f : Fin (fiberRep irrG irrSym Λ).dim),
      (fiberRep irrG irrSym Λ).act (fun t => g (canonPerm Λ.sizes Λ.sum_sizes c t), 1)
        (fun x => u (e1.symm x)) f =
      (tensorRep R1 S1).act (g, ()) u (e1.symm f) := by
    intro g u f
    set p := finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim f
    -- Expand (fiberRep.act (g_tw, 1)) using baseSRep.act_one
    dsimp [fiberRep, tensorRep]
    have hS1 : ∀ j : Fin (baseSRep irrSym Λ).dim,
        (baseSRep irrSym Λ).act 1 (stdBasis j) p.2 = if j = p.2 then 1 else 0 := by
      intro j; rw [(baseSRep irrSym Λ).act_one]; dsimp [stdBasis]
      by_cases hj : j = p.2
      · subst hj; simp
      · rw [if_neg (Ne.symm hj), if_neg hj]
    have hL : ∀ i : Fin (baseGRep irrG Λ).dim,
        kFinSum (fun j : Fin (baseSRep irrSym Λ).dim =>
          (baseGRep irrG Λ).act (fun t => g (canonPerm Λ.sizes Λ.sum_sizes c t)) (stdBasis i) p.1 *
          (baseSRep irrSym Λ).act 1 (stdBasis j) p.2 *
          u (e1.symm ((finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim).symm (i, j)))) =
        (baseGRep irrG Λ).act (fun t => g (canonPerm Λ.sizes Λ.sum_sizes c t)) (stdBasis i) p.1 *
          u ((finProdEquiv R1.dim S1.dim).symm (tw1.symm i, p.2)) := by
      intro i
      have hfn : (fun j : Fin (baseSRep irrSym Λ).dim =>
          (baseGRep irrG Λ).act (fun t => g (canonPerm Λ.sizes Λ.sum_sizes c t)) (stdBasis i) p.1 *
          (baseSRep irrSym Λ).act 1 (stdBasis j) p.2 *
          u (e1.symm ((finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim).symm (i, j)))) =
          fun j => if j = p.2 then
            (baseGRep irrG Λ).act (fun t => g (canonPerm Λ.sizes Λ.sum_sizes c t)) (stdBasis i) p.1 *
            u ((finProdEquiv R1.dim S1.dim).symm (tw1.symm i, j)) else 0 := by
        funext j; rw [hS1 j]
        by_cases hj : j = p.2
        · rw [if_pos hj, if_pos hj, mul_one]
          congr 2
          have he1_inv : e1.symm ((finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim).symm (i, j)) =
              (finProdEquiv R1.dim S1.dim).symm (tw1.symm i, j) := by
            apply e1.injective
            refine (e1.apply_symm_apply _).trans ?_
            symm
            change (finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim).symm
              (tw1 ((finProdEquiv R1.dim S1.dim ((finProdEquiv R1.dim S1.dim).symm (tw1.symm i, j))).1),
               (finProdEquiv R1.dim S1.dim ((finProdEquiv R1.dim S1.dim).symm (tw1.symm i, j))).2) = _
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact he1_inv
        · rw [if_neg hj, if_neg hj, mul_zero, zero_mul]
      rw [hfn, kFinSum_ite_eq]
    have hL' : (fun i : Fin (baseGRep irrG Λ).dim =>
        kFinSum (fun j : Fin (baseSRep irrSym Λ).dim =>
          (baseGRep irrG Λ).act (fun t => g (canonPerm Λ.sizes Λ.sum_sizes c t)) (stdBasis i) p.1 *
          (baseSRep irrSym Λ).act 1 (stdBasis j) p.2 *
          u (e1.symm ((finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim).symm (i, j))))) =
        fun i => (baseGRep irrG Λ).act (fun t => g (canonPerm Λ.sizes Λ.sum_sizes c t)) (stdBasis i) p.1 *
          u ((finProdEquiv R1.dim S1.dim).symm (tw1.symm i, p.2)) := funext hL
    change kFinSum (fun i => kFinSum (fun j =>
      (baseGRep irrG Λ).act (fun t => g (canonPerm Λ.sizes Λ.sum_sizes c t)) (stdBasis i) p.1 *
      (baseSRep irrSym Λ).act 1 (stdBasis j) p.2 *
      u (e1.symm ((finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim).symm (i, j))))) = _
    rw [hL']
    have hR : ∀ i : Fin R1.dim,
        kFinSum (fun j : Fin S1.dim =>
          R1.act g (stdBasis i) (finProdEquiv R1.dim S1.dim (e1.symm f)).1 *
          S1.act () (stdBasis j) (finProdEquiv R1.dim S1.dim (e1.symm f)).2 *
          u ((finProdEquiv R1.dim S1.dim).symm (i, j))) =
        R1.act g (stdBasis i) (tw1.symm p.1) * u ((finProdEquiv R1.dim S1.dim).symm (i, p.2)) := by
      intro i
      have he1f : finProdEquiv R1.dim S1.dim (e1.symm f) = (tw1.symm p.1, p.2) :=
        (finProdEquiv R1.dim S1.dim).apply_symm_apply _
      rw [he1f]
      have hfn : (fun j : Fin (baseSRep irrSym Λ).dim =>
          R1.act g (stdBasis i) (tw1.symm p.1) * S1.act () (stdBasis j) p.2 *
            u ((finProdEquiv R1.dim S1.dim).symm (i, j))) =
          fun j : Fin (baseSRep irrSym Λ).dim =>
            if j = p.2 then R1.act g (stdBasis i) (tw1.symm p.1) * u ((finProdEquiv R1.dim S1.dim).symm (i, j)) else 0 := by
        funext j; dsimp [S1, trivRepDim, stdBasis]
        by_cases hj : j = p.2
        · subst hj; simp
        · rw [if_neg (Ne.symm hj), if_neg hj, mul_zero, zero_mul]
      change kFinSum (fun j : Fin (baseSRep irrSym Λ).dim =>
        R1.act g (stdBasis i) (tw1.symm p.1) * S1.act () (stdBasis j) p.2 *
          u ((finProdEquiv R1.dim S1.dim).symm (i, j))) = _
      rw [hfn, kFinSum_ite_eq]
    have hR' : (fun i : Fin R1.dim => kFinSum (fun j : Fin S1.dim =>
        R1.act g (stdBasis i) (finProdEquiv R1.dim S1.dim (e1.symm f)).1 *
        S1.act () (stdBasis j) (finProdEquiv R1.dim S1.dim (e1.symm f)).2 *
        u ((finProdEquiv R1.dim S1.dim).symm (i, j)))) =
      fun i : Fin R1.dim => R1.act g (stdBasis i) (tw1.symm p.1) * u ((finProdEquiv R1.dim S1.dim).symm (i, p.2)) :=
      funext hR
    refine (?_ : kFinSum (fun i : Fin (baseGRep irrG Λ).dim =>
        (baseGRep irrG Λ).act (fun t => g (canonPerm Λ.sizes Λ.sum_sizes c t)) (stdBasis i) p.1 *
          u ((finProdEquiv R1.dim S1.dim).symm (tw1.symm i, p.2))) =
      kFinSum (fun i : Fin R1.dim =>
        R1.act g (stdBasis i) (tw1.symm p.1) * u ((finProdEquiv R1.dim S1.dim).symm (i, p.2)))).trans
      (congrArg kFinSum hR').symm
    rw [← rep_act_expand (baseGRep irrG Λ), ← rep_act_expand R1]
    exact twistBaseGEquiv_act irrG Λ c g (fun a => u ((finProdEquiv R1.dim S1.dim).symm (a, p.2))) p.1
  have hact2 : ∀ (g : Fin n → G) (v2 : Fin (fiberRep irrG irrSym Μ).dim → k) (t : Fin (tensorRep R2 S2).dim),
      (fiberRep irrG irrSym Μ).act (fun s => g (canonPerm Μ.sizes Μ.sum_sizes c' s), 1) v2 (e2.symm t) =
      (tensorRep R2 S2).act (g, ()) (fun x => v2 (e2.symm x)) t := by
    intro g v2 t
    set q := finProdEquiv R2.dim S2.dim t
    let q2 : Fin (baseSRep irrSym Μ).dim := q.2
    dsimp [fiberRep, tensorRep]
    have he2t : finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim (e2.symm t) = (tw2 q.1, q2) := by
      have h1 : e2.symm t = (finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim).symm (tw2 q.1, q2) := by
        apply e2.injective
        refine (e2.apply_symm_apply t).trans ?_
        symm
        change (finProdEquiv R2.dim S2.dim).symm
          (tw2.symm ((finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim
            ((finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim).symm (tw2 q.1, q2))).1),
           (finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim
            ((finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim).symm (tw2 q.1, q2))).2) = t
        rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        exact (finProdEquiv R2.dim S2.dim).symm_apply_apply t
      exact (congrArg (finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim) h1).trans
        ((finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim).apply_symm_apply _)
    change kFinSum (fun i => kFinSum (fun j =>
      (baseGRep irrG Μ).act (fun s => g (canonPerm Μ.sizes Μ.sum_sizes c' s)) (stdBasis i)
        (finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim (e2.symm t)).1 *
      (baseSRep irrSym Μ).act 1 (stdBasis j)
        (finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim (e2.symm t)).2 *
      v2 ((finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim).symm (i, j)))) = _
    rw [he2t]
    have hS2 : ∀ j : Fin (baseSRep irrSym Μ).dim,
        (baseSRep irrSym Μ).act 1 (stdBasis j) q2 = if j = q2 then 1 else 0 := by
      intro j; rw [(baseSRep irrSym Μ).act_one]; dsimp [stdBasis]
      by_cases hj : j = q2
      · subst hj; simp
      · rw [if_neg (Ne.symm hj), if_neg hj]
    have hL : ∀ i : Fin (baseGRep irrG Μ).dim,
        kFinSum (fun j : Fin (baseSRep irrSym Μ).dim =>
          (baseGRep irrG Μ).act (fun s => g (canonPerm Μ.sizes Μ.sum_sizes c' s)) (stdBasis i) (tw2 q.1) *
          (baseSRep irrSym Μ).act 1 (stdBasis j) q2 *
          v2 ((finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim).symm (i, j))) =
        (baseGRep irrG Μ).act (fun s => g (canonPerm Μ.sizes Μ.sum_sizes c' s)) (stdBasis i) (tw2 q.1) *
          v2 ((finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim).symm (i, q2)) := by
      intro i
      have hfn : (fun j : Fin (baseSRep irrSym Μ).dim =>
          (baseGRep irrG Μ).act (fun s => g (canonPerm Μ.sizes Μ.sum_sizes c' s)) (stdBasis i) (tw2 q.1) *
          (baseSRep irrSym Μ).act 1 (stdBasis j) q2 *
          v2 ((finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim).symm (i, j))) =
          fun j : Fin (baseSRep irrSym Μ).dim => if j = q2 then
            (baseGRep irrG Μ).act (fun s => g (canonPerm Μ.sizes Μ.sum_sizes c' s)) (stdBasis i) (tw2 q.1) *
            v2 ((finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim).symm (i, j)) else 0 := by
        funext j; rw [hS2 j]
        by_cases hj : j = q2
        · rw [if_pos hj, if_pos hj, mul_one]
        · rw [if_neg hj, if_neg hj, mul_zero, zero_mul]
      rw [hfn, kFinSum_ite_eq]
    have hL' : (fun i : Fin (baseGRep irrG Μ).dim => kFinSum (fun j : Fin (baseSRep irrSym Μ).dim =>
        (baseGRep irrG Μ).act (fun s => g (canonPerm Μ.sizes Μ.sum_sizes c' s)) (stdBasis i) (tw2 q.1) *
        (baseSRep irrSym Μ).act 1 (stdBasis j) q2 *
        v2 ((finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim).symm (i, j)))) =
      fun i : Fin (baseGRep irrG Μ).dim =>
        (baseGRep irrG Μ).act (fun s => g (canonPerm Μ.sizes Μ.sum_sizes c' s)) (stdBasis i) (tw2 q.1) *
        v2 ((finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim).symm (i, q2)) := funext hL
    rw [hL']
    have hR : ∀ i : Fin R2.dim,
        kFinSum (fun j : Fin (baseSRep irrSym Μ).dim =>
          R2.act g (stdBasis i) q.1 * S2.act () (stdBasis j) q2 *
            v2 (e2.symm ((finProdEquiv R2.dim S2.dim).symm (i, j)))) =
        R2.act g (stdBasis i) q.1 *
          v2 ((finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim).symm (tw2 i, q2)) := by
      intro i
      have hfn : (fun j : Fin (baseSRep irrSym Μ).dim =>
          R2.act g (stdBasis i) q.1 * S2.act () (stdBasis j) q2 *
            v2 (e2.symm ((finProdEquiv R2.dim S2.dim).symm (i, j)))) =
          fun j : Fin (baseSRep irrSym Μ).dim => if j = q2 then
            R2.act g (stdBasis i) q.1 *
            v2 ((finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim).symm (tw2 i, j)) else 0 := by
        funext j; dsimp [S2, trivRepDim, stdBasis]
        by_cases hj : j = q2
        · rw [if_pos hj, if_pos (Eq.symm hj), mul_one]
          congr 2
          apply e2.injective
          refine (e2.apply_symm_apply _).trans ?_
          symm
          change (finProdEquiv R2.dim S2.dim).symm
            (tw2.symm ((finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim
              ((finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim).symm (tw2 i, j))).1),
             (finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim
              ((finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim).symm (tw2 i, j))).2) = _
          rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]; rfl
        · rw [if_neg (Ne.symm hj), if_neg hj, mul_zero, zero_mul]
      rw [hfn, kFinSum_ite_eq]
    have hR' : (fun i : Fin R2.dim => kFinSum (fun j : Fin (baseSRep irrSym Μ).dim =>
        R2.act g (stdBasis i) q.1 * S2.act () (stdBasis j) q2 *
          v2 (e2.symm ((finProdEquiv R2.dim S2.dim).symm (i, j))))) =
      fun i : Fin R2.dim => R2.act g (stdBasis i) q.1 *
        v2 ((finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim).symm (tw2 i, q2)) := funext hR
    change _ = kFinSum (fun i : Fin R2.dim => kFinSum (fun j : Fin (baseSRep irrSym Μ).dim =>
      R2.act g (stdBasis i) q.1 * S2.act () (stdBasis j) q2 *
        v2 (e2.symm ((finProdEquiv R2.dim S2.dim).symm (i, j)))))
    rw [hR']
    rw [← rep_act_expand (baseGRep irrG Μ), ← rep_act_expand R2]
    have htw := twistBaseGEquiv_act irrG Μ c' g
      (fun a => v2 ((finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim).symm (tw2 a, q.2))) (tw2 q.1)
    rw [tw2.symm_apply_apply] at htw
    have hfn_eq : (fun a => v2 ((finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim).symm (tw2 (tw2.symm a), q.2))) =
        fun a => v2 ((finProdEquiv (baseGRep irrG Μ).dim (baseSRep irrSym Μ).dim).symm (a, q.2)) := by
      funext a; rw [tw2.apply_symm_apply]
    rw [hfn_eq] at htw
    exact htw
  let Φ : RepHom (tensorRep R1 S1) (tensorRep R2 S2) := {
    toFun := fun u t =>
      sliceColor irrG irrSym Μ c'_idx (F.toFun (embedColor irrG irrSym Λ c_idx (fun x => u (e1.symm x)))) (e2.symm t)
    map_add := fun u1 u2 => by
      funext t
      have he : embedColor irrG irrSym Λ c_idx (fun x => vAdd u1 u2 (e1.symm x)) =
          vAdd (embedColor irrG irrSym Λ c_idx (fun x => u1 (e1.symm x)))
               (embedColor irrG irrSym Λ c_idx (fun x => u2 (e1.symm x))) := by
        funext idx; dsimp [embedColor, vAdd]; split <;> simp
      rw [he, F.map_add]; rfl
    map_smul := fun a u => by
      funext t
      have he : embedColor irrG irrSym Λ c_idx (fun x => vSmul a u (e1.symm x)) =
          vSmul a (embedColor irrG irrSym Λ c_idx (fun x => u (e1.symm x))) := by
        funext idx; dsimp [embedColor, vSmul]; split <;> simp
      rw [he, F.map_smul]; rfl
    map_act := fun g u => by
      funext t
      have he : embedColor irrG irrSym Λ c_idx (fun x => (tensorRep R1 S1).act g u (e1.symm x)) =
          (wreathIrrep irrG irrSym Λ).act ⟨g.1, 1⟩ (embedColor irrG irrSym Λ c_idx (fun x => u (e1.symm x))) := by
        funext idx
        set p := finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim idx
        have hidx : idx = (finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim).symm (p.1, p.2) :=
          ((finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim).symm_apply_apply idx).symm
        rw [hidx]
        have hact_s := congrFun (wreathIrrep_act_vec irrG irrSym Λ g.1
          (embedColor irrG irrSym Λ c_idx (fun x => u (e1.symm x))) p.1) p.2
        change embedColor irrG irrSym Λ c_idx (fun x => (tensorRep R1 S1).act g u (e1.symm x))
            ((finProdEquiv _ _).symm (p.1, p.2)) =
          sliceColor irrG irrSym Λ p.1 ((wreathIrrep irrG irrSym Λ).act ⟨g.1, 1⟩
            (embedColor irrG irrSym Λ c_idx (fun x => u (e1.symm x)))) p.2
        rw [hact_s]
        dsimp [embedColor]
        rw [Equiv.apply_symm_apply]
        by_cases hp : p.1 = c_idx
        · subst hp
          rw [if_pos rfl]
          have hsl : sliceColor irrG irrSym Λ p.1 (embedColor irrG irrSym Λ p.1 (fun x => u (e1.symm x))) =
              fun x => u (e1.symm x) := by
            funext x; dsimp [sliceColor, embedColor]; rw [Equiv.apply_symm_apply, if_pos rfl]
          rw [hsl]
          exact (hact1 g.1 u p.2).symm
        · rw [if_neg hp]
          have hsl0 : sliceColor irrG irrSym Λ p.1 (embedColor irrG irrSym Λ c_idx (fun x => u (e1.symm x))) = vZero := by
            funext x; dsimp [sliceColor, embedColor, vZero]; rw [Equiv.apply_symm_apply, if_neg hp]
          rw [hsl0]
          exact (congrFun (linear_map_vZero ((fiberRep irrG irrSym Λ).act _)
            ((fiberRep irrG irrSym Λ).act_smul _)) p.2).symm
      rw [he, F.map_act, wreathIrrep_act_vec]
      exact hact2 g.1 _ t
  }
  have hzeroR : ∀ f : RepHom R1 R2, ∀ u, f.toFun u = vZero :=
    piTensorRep_hom_zero (fun t : Fin n => irrG (c.val t)) (fun t : Fin n => irrG (c'.val t))
      ⟨t0, hirrG_ne (c.val t0) (c'.val t0) ht0⟩
  have hΦ0 := tensorRep_hom_zero_left R1 R2 S1 S2 hzeroR Φ
  funext f
  have h0 := congrFun (hΦ0 (fun y => w (e1 y))) (e2 f)
  dsimp [Φ, vZero] at h0
  rw [e2.symm_apply_apply] at h0
  have hw : (fun x => w (e1 (e1.symm x))) = w := by funext x; rw [e1.apply_symm_apply]
  rw [hw] at h0
  exact h0

/-- Schur intertwiner theorem for `wreathIrrep`:
    - If `Λ ≠ Μ`, every `G ≀ S_n`-homomorphism `V^Λ -> V^Μ` is zero.
    - If `Λ = Μ`, every `G ≀ S_n`-endomorphism of `V^Λ` is scalar. -/
private theorem wreathIrrep_hom_zero (irrG : Fin r → FinRep G k)
    (hirrG_ne : ∀ i j : Fin r, i ≠ j → ∀ (f : RepHom (irrG i) (irrG j)) v, f.toFun v = vZero)
    (hirrG_dim : ∀ i : Fin r, 0 < (irrG i).dim)
    (hirrG_schur : ∀ i (f : RepHom (irrG i) (irrG i)), ∃ c : k, ∀ v, f.toFun v = vSmul c v)
    (irrSym : ∀ (m : Nat), Partition m → FinRep (Equiv.Perm (Fin m)) k)
    (hirrSym_ne : ∀ m, m ≤ n → ∀ (lam mu : Partition m), lam ≠ mu →
      ∀ (f : RepHom (irrSym m lam) (irrSym m mu)) v, f.toFun v = vZero)
    (Λ Μ : Multipartition r n) (hne : Λ ≠ Μ)
    (F : RepHom (wreathIrrep irrG irrSym Λ) (wreathIrrep irrG irrSym Μ)) :
    ∀ v, F.toFun v = vZero := by
  by_cases hsz : Λ.sizes = Μ.sizes
  · -- Same sizes, different diagrams
    rcases Λ with ⟨sizes, hsum, d1⟩
    rcases Μ with ⟨sizes2, hsum2, d2⟩
    dsimp only at hsz
    subst hsz
    -- Now sizes = sizes2 and hsum = hsum2 by proof irrelevance
    let Λ1 : Multipartition r n := ⟨sizes, hsum, d1⟩
    let Μ1 : Multipartition r n := ⟨sizes, hsum, d2⟩
    have hd_ne : ∃ i0 : Fin r, d1 i0 ≠ d2 i0 := by
      by_contra hall
      apply hne
      congr 1; funext i
      by_contra hi
      exact hall ⟨i, hi⟩
    rcases hd_ne with ⟨i0, hi0⟩
    have hi0_le : sizes i0 ≤ n := by
      rw [← hsum]
      have hle : ∀ {p : Nat} (f : Fin p → Nat) (j : Fin p), f j ≤ natFinSum f := by
        intro p; induction p with
        | zero => intro _ j; exact Fin.elim0 j
        | succ p' ihp =>
          intro f j
          refine Fin.lastCases ?_ ?_ j
          · change f (Fin.last p') ≤ natFinSum (fun i : Fin p' => f i.castSucc) + f (Fin.last p')
            omega
          · intro j0
            have h0 := ihp (fun i : Fin p' => f i.castSucc) j0
            change f j0.castSucc ≤ natFinSum (fun i : Fin p' => f i.castSucc) + f (Fin.last p')
            omega
      exact hle sizes i0
    -- Restrict F to baseColor c0
    set c0 := baseColor sizes hsum
    set c0_idx := (coloringEnum sizes n).symm c0
    let S1 := trivRepDim Unit k (baseSRep irrSym Λ1).dim
    let S2 := trivRepDim Unit k (baseSRep irrSym Μ1).dim
    -- Base G^n-homomorphism on fiber at c0
    let F0 : RepHom (tensorRep (baseGRep irrG Λ1) S1) (tensorRep (baseGRep irrG Λ1) S2) := {
      toFun := fun w => sliceColor irrG irrSym Μ1 c0_idx (F.toFun (embedColor irrG irrSym Λ1 c0_idx w))
      map_add := fun u1 u2 => by
        funext f
        have hF : F.toFun (embedColor irrG irrSym Λ1 c0_idx (vAdd u1 u2)) =
            vAdd (F.toFun (embedColor irrG irrSym Λ1 c0_idx u1)) (F.toFun (embedColor irrG irrSym Λ1 c0_idx u2)) := by
          rw [← F.map_add]; congr 1; funext idx; dsimp [embedColor, vAdd]; split <;> simp
        exact congrFun hF ((finProdEquiv _ _).symm (c0_idx, f))
      map_smul := fun a u => by
        funext f
        have hF : F.toFun (embedColor irrG irrSym Λ1 c0_idx (vSmul a u)) =
            vSmul a (F.toFun (embedColor irrG irrSym Λ1 c0_idx u)) := by
          rw [← F.map_smul]; congr 1; funext idx; dsimp [embedColor, vSmul]; split <;> simp
        exact congrFun hF ((finProdEquiv _ _).symm (c0_idx, f))
      map_act := fun g u => by
        have hact_base : ∀ (M : Multipartition r n) (hszM : M.sizes = sizes) (w : Fin (fiberRep irrG irrSym M).dim → k),
            True := fun _ _ _ => trivial
        -- Since canonPerm c0 = 1, ⟨g.1, 1⟩ acts on c0-slice as (fiberRep.act (g.1, 1)) = (tensorRep baseGRep trivRep).act (g.1, ())
        have hfiber_g : ∀ (d : ∀ i : Fin r, Partition (sizes i)) (w : Fin (fiberRep irrG irrSym ⟨sizes, hsum, d⟩).dim → k),
            (fiberRep irrG irrSym ⟨sizes, hsum, d⟩).act (g.1, 1) w =
            (tensorRep (baseGRep irrG Λ1) (trivRepDim Unit k (baseSRep irrSym ⟨sizes, hsum, d⟩).dim)).act g w := by
          intro d w
          funext f
          dsimp [fiberRep, tensorRep]
          congr 1; funext i; congr 1; funext j
          rw [(baseSRep irrSym ⟨sizes, hsum, d⟩).act_one]
          rfl
        have he : embedColor irrG irrSym Λ1 c0_idx ((tensorRep (baseGRep irrG Λ1) S1).act g u) =
            (wreathIrrep irrG irrSym Λ1).act ⟨g.1, 1⟩ (embedColor irrG irrSym Λ1 c0_idx u) := by
          funext idx
          set p := finProdEquiv (numColorings sizes n) (fiberRep irrG irrSym Λ1).dim idx
          have hidx : idx = (finProdEquiv (numColorings sizes n) (fiberRep irrG irrSym Λ1).dim).symm (p.1, p.2) :=
            ((finProdEquiv (numColorings sizes n) (fiberRep irrG irrSym Λ1).dim).symm_apply_apply idx).symm
          rw [hidx]
          have hs := congrFun (wreathIrrep_act_vec irrG irrSym Λ1 g.1 (embedColor irrG irrSym Λ1 c0_idx u) p.1) p.2
          change embedColor irrG irrSym Λ1 c0_idx ((tensorRep (baseGRep irrG Λ1) S1).act g u) ((finProdEquiv _ _).symm (p.1, p.2)) =
            sliceColor irrG irrSym Λ1 p.1 ((wreathIrrep irrG irrSym Λ1).act ⟨g.1, 1⟩ (embedColor irrG irrSym Λ1 c0_idx u)) p.2
          rw [hs]
          dsimp [embedColor]
          rw [Equiv.apply_symm_apply]
          by_cases hp : p.1 = c0_idx
          · rw [hp, if_pos rfl]
            have hsl : sliceColor irrG irrSym Λ1 c0_idx (embedColor irrG irrSym Λ1 c0_idx u) = u := by
              funext x; dsimp [sliceColor, embedColor]; rw [Equiv.apply_symm_apply, if_pos rfl]
            rw [hsl, Equiv.apply_symm_apply, canonPerm_base]
            exact (congrFun (hfiber_g d1 u) p.2).symm
          · rw [if_neg hp]
            have hsl0 : sliceColor irrG irrSym Λ1 p.1 (embedColor irrG irrSym Λ1 c0_idx u) = vZero := by
              funext x; dsimp [sliceColor, embedColor, vZero]; rw [Equiv.apply_symm_apply, if_neg hp]
            rw [hsl0]
            exact (congrFun (linear_map_vZero ((fiberRep irrG irrSym Λ1).act _)
              ((fiberRep irrG irrSym Λ1).act_smul _)) p.2).symm
        change sliceColor irrG irrSym Μ1 c0_idx (F.toFun (embedColor irrG irrSym Λ1 c0_idx ((tensorRep (baseGRep irrG Λ1) S1).act g u))) = _
        rw [he, F.map_act, wreathIrrep_act_vec, Equiv.apply_symm_apply, canonPerm_base]
        exact hfiber_g d2 _
    }
    have hdim_baseG : 0 < (baseGRep irrG Λ1).dim := by
      rw [baseGRep_dim]
      have hprod : ∀ {p : Nat} (f : Fin p → Nat), (∀ i, 0 < f i) → 0 < natFinProd f := by
        intro p; induction p with
        | zero => intro _ _; exact Nat.zero_lt_one
        | succ p' ihp => intro f hf; exact Nat.mul_pos (ihp _ (fun i => hf i.castSucc)) (hf (Fin.last p'))
      exact hprod _ (fun i => Nat.pow_pos (hirrG_dim i))
    have hschur_baseG : ∀ f : RepHom (baseGRep irrG Λ1) (baseGRep irrG Λ1), ∃ c : k, ∀ v, f.toFun v = vSmul c v :=
      piTensorRep_hom_scalar (fun t : Fin n => irrG (c0.val t))
        (fun t => hirrG_dim (c0.val t)) (fun t => hirrG_schur (c0.val t))
    rcases tensorRep_hom_factor_left (baseGRep irrG Λ1) hdim_baseG hschur_baseG S1 S2 F0 with ⟨ψ0, hψ0⟩
    -- Show ψ0 is a RepHom (baseSRep Λ1) (baseSRep Μ1) using the all-zeros index a0 fixed by permBaseGIdx!
    let a0 : Fin (baseGRep irrG Λ1).dim :=
      (piTensorEquiv (fun t : Fin n => irrG (c0.val t))).symm (fun t => ⟨0, hirrG_dim (c0.val t)⟩)
    have ha0_fix : ∀ (τ : ∀ i : Fin r, Equiv.Perm (Fin (sizes i))),
        permBaseGIdx irrG Λ1 (blockPerm sizes hsum τ) (blockPerm_color sizes hsum τ) a0 = a0 := by
      intro τ
      change (piTensorEquiv (fun t => irrG (c0.val t))).symm _ = _
      congr 1; funext t
      rw [congrFun ((piTensorEquiv (fun s => irrG (c0.val s))).apply_symm_apply _) _]
      rfl
    -- Action of ⟨1, blockPerm τ⟩ on embedColor c0_idx w
    have hact_blk : ∀ (d : ∀ i : Fin r, Partition (sizes i)) (τ : ∀ i : Fin r, Equiv.Perm (Fin (sizes i)))
        (w : Fin (fiberRep irrG irrSym ⟨sizes, hsum, d⟩).dim → k),
        (wreathIrrep irrG irrSym ⟨sizes, hsum, d⟩).act ⟨fun _ => 1, blockPerm sizes hsum τ⟩
          (embedColor irrG irrSym ⟨sizes, hsum, d⟩ c0_idx w) =
        embedColor irrG irrSym ⟨sizes, hsum, d⟩ c0_idx
          ((fiberRep irrG irrSym ⟨sizes, hsum, d⟩).act (1, τ)
            (permFiber irrG irrSym ⟨sizes, hsum, d⟩ (blockPerm sizes hsum τ) (blockPerm_color sizes hsum τ) w)) := by
      intro d τ w
      funext idx
      set p := finProdEquiv (numColorings sizes n) (fiberRep irrG irrSym ⟨sizes, hsum, d⟩).dim idx
      set c' := coloringEnum sizes n p.1
      have hact_c0 : actColor (blockPerm sizes hsum τ)⁻¹ c0 = c0 := by
        apply Subtype.ext; funext t
        change c0.val (((blockPerm sizes hsum τ)⁻¹)⁻¹ t) = c0.val t
        rw [inv_inv]
        exact blockPerm_color sizes hsum τ t
      by_cases hp : p.1 = c0_idx
      · have hc' : c' = c0 := by dsimp [c']; rw [hp, Equiv.apply_symm_apply]
        have hτeq : (canonPerm sizes hsum c')⁻¹ * blockPerm sizes hsum τ *
            canonPerm sizes hsum (actColor (blockPerm sizes hsum τ)⁻¹ c') = blockPerm sizes hsum τ := by
          rw [hc', hact_c0, canonPerm_base, inv_one, one_mul, mul_one]
        have hblkeq : extractBlockPerm sizes hsum
            ((canonPerm sizes hsum c')⁻¹ * blockPerm sizes hsum τ *
              canonPerm sizes hsum (actColor (blockPerm sizes hsum τ)⁻¹ c'))
            (cocycle_preserves_base sizes hsum (blockPerm sizes hsum τ) c') = τ := by
          have hcongr : ∀ (σ1 σ2 : Equiv.Perm (Fin n)) (h1 h2), σ1 = σ2 →
              extractBlockPerm sizes hsum σ1 h1 = extractBlockPerm sizes hsum σ2 h2 := by
            intro σ1 σ2 h1 h2 heq; subst heq; rfl
          rw [hcongr _ _ _ (blockPerm_color sizes hsum τ) hτeq]
          exact extract_blockPerm sizes hsum τ (blockPerm_color sizes hsum τ)
        have hpfeq : ∀ u, permFiber irrG irrSym ⟨sizes, hsum, d⟩
            ((canonPerm sizes hsum c')⁻¹ * blockPerm sizes hsum τ *
              canonPerm sizes hsum (actColor (blockPerm sizes hsum τ)⁻¹ c'))
            (cocycle_preserves_base sizes hsum (blockPerm sizes hsum τ) c') u =
            permFiber irrG irrSym ⟨sizes, hsum, d⟩ (blockPerm sizes hsum τ) (blockPerm_color sizes hsum τ) u := by
          intro u
          have hcongr : ∀ (σ1 σ2 : Equiv.Perm (Fin n)) (h1 h2), σ1 = σ2 →
              permFiber irrG irrSym ⟨sizes, hsum, d⟩ σ1 h1 u = permFiber irrG irrSym ⟨sizes, hsum, d⟩ σ2 h2 u := by
            intro σ1 σ2 h1 h2 heq; subst heq; rfl
          exact hcongr _ _ _ _ hτeq
        have hsl : (fun f => embedColor irrG irrSym ⟨sizes, hsum, d⟩ c0_idx w
            ((finProdEquiv _ _).symm ((coloringEnum sizes n).symm (actColor (blockPerm sizes hsum τ)⁻¹ c'), f))) = w := by
          funext f; dsimp [embedColor]; rw [Equiv.apply_symm_apply, hc', hact_c0, if_pos rfl]
        change (fiberRep irrG irrSym ⟨sizes, hsum, d⟩).act (1, _) (permFiber _ _ _ _ _ _) p.2 =
          embedColor irrG irrSym ⟨sizes, hsum, d⟩ c0_idx _ idx
        rw [hblkeq, hpfeq, hsl]
        dsimp [embedColor]; rw [if_pos hp]
      · have hne_c : actColor (blockPerm sizes hsum τ)⁻¹ c' ≠ c0 := by
          intro heq
          apply hp
          have h1 := congrArg (actColor (blockPerm sizes hsum τ)) (heq.trans hact_c0.symm)
          rw [← actColor_mul, ← actColor_mul, mul_inv_cancel, actColor_one, actColor_one] at h1
          have h2 : p.1 = (coloringEnum sizes n).symm c0 := by
            apply (coloringEnum sizes n).injective
            rw [Equiv.apply_symm_apply]; exact h1
          exact h2
        have hne_idx : (coloringEnum sizes n).symm (actColor (blockPerm sizes hsum τ)⁻¹ c') ≠ c0_idx :=
          fun h => hne_c ((coloringEnum sizes n).symm.injective h)
        have hsl0 : (fun f => embedColor irrG irrSym ⟨sizes, hsum, d⟩ c0_idx w
            ((finProdEquiv _ _).symm ((coloringEnum sizes n).symm (actColor (blockPerm sizes hsum τ)⁻¹ c'), f))) = vZero := by
          funext f; dsimp [embedColor, vZero]; rw [Equiv.apply_symm_apply, if_neg hne_idx]
        have hpf0 : ∀ (σ : Equiv.Perm (Fin n)) (hσ), permFiber irrG irrSym ⟨sizes, hsum, d⟩ σ hσ vZero = vZero :=
          fun _ _ => rfl
        change (fiberRep irrG irrSym ⟨sizes, hsum, d⟩).act _ (permFiber _ _ _ _ _ _) p.2 =
          embedColor irrG irrSym ⟨sizes, hsum, d⟩ c0_idx _ idx
        rw [hsl0, hpf0]
        rw [linear_map_vZero ((fiberRep irrG irrSym ⟨sizes, hsum, d⟩).act _)
          ((fiberRep irrG irrSym ⟨sizes, hsum, d⟩).act_smul _)]
        dsimp [embedColor, vZero]; rw [if_neg hp]
    -- Show ψ0 is S_{sizes}-equivariant
    let ψ : RepHom (baseSRep irrSym Λ1) (baseSRep irrSym Μ1) := {
      toFun := ψ0.toFun
      map_add := ψ0.map_add
      map_smul := ψ0.map_smul
      map_act := fun τ u => by
        funext j2
        -- Construct pure tensor w(a, j) = (if a = a0 then u j else 0)
        let w : Fin (fiberRep irrG irrSym Λ1).dim → k :=
          fun f => if (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Λ1).dim f).1 = a0 then
            u (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Λ1).dim f).2 else 0
        have hpf_w : permFiber irrG irrSym Λ1 (blockPerm sizes hsum τ) (blockPerm_color sizes hsum τ) w = w := by
          funext f; dsimp [permFiber, w]; rw [Equiv.apply_symm_apply]
          by_cases h1 : (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Λ1).dim f).1 = a0
          · rw [h1, ha0_fix, if_pos rfl]
          · have h2 : permBaseGIdx irrG Λ1 (blockPerm sizes hsum τ) (blockPerm_color sizes hsum τ)
                (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Λ1).dim f).1 ≠ a0 := fun heq =>
              h1 ((permBaseGIdx irrG Λ1 (blockPerm sizes hsum τ) (blockPerm_color sizes hsum τ)).injective (heq.trans (ha0_fix τ).symm))
            rw [if_neg h1, if_neg h2]
        have hfiber_w : ∀ (d : ∀ i : Fin r, Partition (sizes i))
            (u' : Fin (baseSRep irrSym ⟨sizes, hsum, d⟩).dim → k),
            (fiberRep irrG irrSym ⟨sizes, hsum, d⟩).act (1, τ)
              (fun f => if (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym ⟨sizes, hsum, d⟩).dim f).1 = a0 then
                u' (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym ⟨sizes, hsum, d⟩).dim f).2 else 0) =
            (fun f => if (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym ⟨sizes, hsum, d⟩).dim f).1 = a0 then
              (baseSRep irrSym ⟨sizes, hsum, d⟩).act τ u'
                (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym ⟨sizes, hsum, d⟩).dim f).2 else 0) := by
          intro d u'; funext f
          set p := finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym ⟨sizes, hsum, d⟩).dim f
          dsimp [fiberRep, tensorRep]
          have hG1 : ∀ a : Fin (baseGRep irrG Λ1).dim, (baseGRep irrG Λ1).act 1 (stdBasis a) p.1 = if a = p.1 then 1 else 0 := by
            intro a; rw [(baseGRep irrG Λ1).act_one]; dsimp [stdBasis]
            by_cases ha : a = p.1
            · subst ha; simp
            · rw [if_neg (Ne.symm ha), if_neg ha]
          have houter : (fun a : Fin (baseGRep irrG Λ1).dim =>
              kFinSum (fun j : Fin (baseSRep irrSym ⟨sizes, hsum, d⟩).dim =>
                (baseGRep irrG Λ1).act 1 (stdBasis a) p.1 *
                (baseSRep irrSym ⟨sizes, hsum, d⟩).act τ (stdBasis j) p.2 *
                (if (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym ⟨sizes, hsum, d⟩).dim
                    ((finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym ⟨sizes, hsum, d⟩).dim).symm (a, j))).1 = a0 then
                  u' (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym ⟨sizes, hsum, d⟩).dim
                    ((finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym ⟨sizes, hsum, d⟩).dim).symm (a, j))).2 else 0))) =
              fun a => if a = p.1 then
                (if a = a0 then kFinSum (fun j => (baseSRep irrSym ⟨sizes, hsum, d⟩).act τ (stdBasis j) p.2 * u' j) else 0)
              else 0 := by
            funext a; rw [hG1 a]
            by_cases ha : a = p.1
            · simp only [if_pos ha]
              by_cases ha0 : a = a0
              · simp only [if_pos ha0]; congr 1; funext j; rw [Equiv.apply_symm_apply, if_pos ha0, one_mul]
              · simp only [if_neg ha0]
                trans (kFinSum (fun _ : Fin (baseSRep irrSym ⟨sizes, hsum, d⟩).dim => (0 : k)))
                · congr 1; funext j; rw [Equiv.apply_symm_apply, if_neg ha0, mul_zero]
                · exact kFinSum_zero
            · simp only [if_neg ha]
              trans (kFinSum (fun _ : Fin (baseSRep irrSym ⟨sizes, hsum, d⟩).dim => (0 : k)))
              · congr 1; funext j; rw [zero_mul, zero_mul]
              · exact kFinSum_zero
          change kFinSum (fun a => kFinSum (fun j =>
            (baseGRep irrG Λ1).act 1 (stdBasis a) p.1 *
            (baseSRep irrSym ⟨sizes, hsum, d⟩).act τ (stdBasis j) p.2 *
            (if (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym ⟨sizes, hsum, d⟩).dim
              ((finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym ⟨sizes, hsum, d⟩).dim).symm (a, j))).1 = a0 then
              u' (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym ⟨sizes, hsum, d⟩).dim
                ((finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym ⟨sizes, hsum, d⟩).dim).symm (a, j))).2
             else 0))) = _
          rw [houter, kFinSum_ite_eq]
          by_cases hp1 : p.1 = a0
          · rw [if_pos hp1, if_pos hp1]; exact (rep_act_expand (baseSRep irrSym ⟨sizes, hsum, d⟩) τ u' p.2).symm
          · rw [if_neg hp1, if_neg hp1]
        -- Also F(embed c0_idx w) is supported on c0_idx with fiber F0 w!
        have hF_emb : ∀ w0 : Fin (fiberRep irrG irrSym Λ1).dim → k,
            F.toFun (embedColor irrG irrSym Λ1 c0_idx w0) =
            embedColor irrG irrSym Μ1 c0_idx (F0.toFun w0) := by
          intro w0; funext idx
          set p := finProdEquiv (numColorings sizes n) (fiberRep irrG irrSym Μ1).dim idx
          dsimp [embedColor]
          by_cases hp : p.1 = c0_idx
          · rw [if_pos hp]
            have hidx : idx = (finProdEquiv (numColorings sizes n) (fiberRep irrG irrSym Μ1).dim).symm (c0_idx, p.2) := by
              rw [← hp]; exact ((finProdEquiv _ _).symm_apply_apply idx).symm
            rw [hidx]; dsimp [F0, sliceColor]; rw [Equiv.apply_symm_apply]
          · rw [if_neg hp]
            have hne_c : (coloringEnum sizes n c0_idx).val ≠ (coloringEnum sizes n p.1).val := fun heq =>
              hp ((coloringEnum sizes n).injective (Subtype.ext heq)).symm
            have h0 := congrFun (wreathIrrep_hom_block_zero irrG hirrG_ne irrSym Λ1 Μ1 F c0_idx p.1 hne_c w0) p.2
            have hidx : idx = (finProdEquiv (numColorings sizes n) (fiberRep irrG irrSym Μ1).dim).symm (p.1, p.2) :=
              ((finProdEquiv _ _).symm_apply_apply idx).symm
            rw [hidx]; exact h0
        have hF0_w : F0.toFun w =
            fun f => if (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim f).1 = a0 then
              ψ0.toFun u (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim f).2 else 0 := by
          funext f
          rw [hψ0 w f]
          set p := finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim f
          by_cases hp : p.1 = a0
          · rw [if_pos hp]
            have harg : (fun j1 => w ((finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Λ1).dim).symm (p.1, j1))) = u := by
              funext j1; dsimp [w]; rw [Equiv.apply_symm_apply, if_pos hp]
            exact congrFun (congrArg ψ0.toFun harg) p.2
          · rw [if_neg hp]
            have harg : (fun j1 => w ((finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Λ1).dim).symm (p.1, j1))) = vZero := by
              funext j1; dsimp [w, vZero]; rw [Equiv.apply_symm_apply, if_neg hp]
            exact (congrFun (congrArg ψ0.toFun harg) p.2).trans (congrFun (linear_map_vZero ψ0.toFun ψ0.map_smul) p.2)
        -- Apply F.map_act ⟨1, blockPerm τ⟩ (embedColor c0_idx w)
        have heq := F.map_act ⟨fun _ => 1, blockPerm sizes hsum τ⟩ (embedColor irrG irrSym Λ1 c0_idx w)
        rw [hact_blk d1 τ w, hpf_w, hfiber_w d1 u] at heq
        have hLHS := hF_emb (fun f : Fin (fiberRep irrG irrSym Λ1).dim =>
          if (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Λ1).dim f).1 = a0 then
            (baseSRep irrSym Λ1).act τ u (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Λ1).dim f).2 else 0)
        have hRHS := hF_emb w
        replace heq : embedColor irrG irrSym Μ1 c0_idx (F0.toFun (fun f : Fin (fiberRep irrG irrSym Λ1).dim =>
            if (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Λ1).dim f).1 = a0 then
              (baseSRep irrSym Λ1).act τ u (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Λ1).dim f).2 else 0)) =
            embedColor irrG irrSym Μ1 c0_idx ((fiberRep irrG irrSym Μ1).act (1, τ)
              (permFiber irrG irrSym Μ1 (blockPerm sizes hsum τ) (blockPerm_color sizes hsum τ)
                (fun f => if (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim f).1 = a0 then
                  ψ0.toFun u (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim f).2 else 0))) := by
          refine hLHS.symm.trans (heq.trans ?_)
          rw [hRHS, hact_blk d2 τ (F0.toFun w), hF0_w]; rfl
        have hpf_w2 : permFiber irrG irrSym Μ1 (blockPerm sizes hsum τ) (blockPerm_color sizes hsum τ)
            (fun f => if (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim f).1 = a0 then
              ψ0.toFun u (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim f).2 else 0) =
            (fun f => if (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim f).1 = a0 then
              ψ0.toFun u (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim f).2 else 0) := by
          funext f
          change (if (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim
              ((finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim).symm
                (permBaseGIdx irrG Λ1 (blockPerm sizes hsum τ) (blockPerm_color sizes hsum τ)
                  (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim f).1,
                 (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim f).2))).1 = a0 then
            ψ0.toFun u (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim
              ((finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim).symm
                (permBaseGIdx irrG Λ1 (blockPerm sizes hsum τ) (blockPerm_color sizes hsum τ)
                  (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim f).1,
                 (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim f).2))).2 else 0) = _
          rw [Equiv.apply_symm_apply]
          by_cases h1 : (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim f).1 = a0
          · rw [h1, ha0_fix, if_pos rfl]
          · have h2 : permBaseGIdx irrG Λ1 (blockPerm sizes hsum τ) (blockPerm_color sizes hsum τ)
                (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim f).1 ≠ a0 := fun heq2 =>
              h1 ((permBaseGIdx irrG Λ1 (blockPerm sizes hsum τ) (blockPerm_color sizes hsum τ)).injective (heq2.trans (ha0_fix τ).symm))
            rw [if_neg h1, if_neg h2]
        rw [hpf_w2] at heq
        replace heq := heq.trans (congrArg (embedColor irrG irrSym Μ1 c0_idx) (hfiber_w d2 (ψ0.toFun u)))
        have heval := congrFun heq
          ((finProdEquiv (numColorings sizes n) (fiberRep irrG irrSym Μ1).dim).symm
            (c0_idx, (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim).symm (a0, j2)))
        dsimp [embedColor] at heval
        rw [Equiv.apply_symm_apply, if_pos rfl, if_pos rfl] at heval
        have heval_rhs : (if (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim
            ((finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim).symm (a0, j2))).1 = a0 then
              (baseSRep irrSym Μ1).act τ (ψ0.toFun u) (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim
                ((finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim).symm (a0, j2))).2 else 0) =
            (baseSRep irrSym Μ1).act τ (ψ0.toFun u) j2 := by
          rw [Equiv.apply_symm_apply, if_pos rfl]
        have heval_lhs : F0.toFun (fun f : Fin (fiberRep irrG irrSym Λ1).dim =>
            if (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Λ1).dim f).1 = a0 then
              (baseSRep irrSym Λ1).act τ u (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Λ1).dim f).2 else 0)
            ((finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim).symm (a0, j2)) =
            ψ0.toFun ((baseSRep irrSym Λ1).act τ u) j2 := by
          refine (hψ0 _ _).trans ?_
          have hpair : finProdEquiv (baseGRep irrG Λ1).dim S2.dim
              ((finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Μ1).dim).symm (a0, j2)) = (a0, j2) :=
            (finProdEquiv (baseGRep irrG Λ1).dim S2.dim).apply_symm_apply (a0, j2)
          rw [hpair]
          have harg : (fun j1 : Fin (baseSRep irrSym Λ1).dim => if (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Λ1).dim
              ((finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Λ1).dim).symm (a0, j1))).1 = a0 then
                (baseSRep irrSym Λ1).act τ u (finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Λ1).dim
                  ((finProdEquiv (baseGRep irrG Λ1).dim (baseSRep irrSym Λ1).dim).symm (a0, j1))).2 else 0) =
              (baseSRep irrSym Λ1).act τ u := by
            funext j1; rw [Equiv.apply_symm_apply, if_pos rfl]
          exact congrFun (congrArg ψ0.toFun harg) j2
        exact heval_lhs.symm.trans (heval.trans heval_rhs)
    }
    -- By piTensorRep_hom_zero on baseSRep, ψ = 0!
    have hψ_zero : ∀ u, ψ.toFun u = vZero :=
      piTensorRep_hom_zero (fun i : Fin r => irrSym (sizes i) (d1 i))
        (fun i : Fin r => irrSym (sizes i) (d2 i))
        ⟨i0, hirrSym_ne (sizes i0) hi0_le (d1 i0) (d2 i0) hi0⟩ ψ
    have hF0_zero : ∀ w, F0.toFun w = vZero := by
      intro w; funext f; rw [hψ0 w f]; exact congrFun (hψ_zero _) _
    -- Lift from c0 to all colorings c via canonPerm c!
    intro v
    rw [wreathIrrep_decomp irrG irrSym Λ1 v, linear_map_vFinSum F.toFun F.map_add F.map_smul]
    have hall0 : (fun c_idx : Fin (numColorings sizes n) =>
        F.toFun (embedColor irrG irrSym Λ1 c_idx (sliceColor irrG irrSym Λ1 c_idx v))) = fun _ => vZero := by
      funext c_idx
      rw [← wreathIrrep_act_canonPerm irrG irrSym Λ1 c_idx, F.map_act]
      have hF_emb0 : F.toFun (embedColor irrG irrSym Λ1 c0_idx (sliceColor irrG irrSym Λ1 c_idx v)) = vZero := by
        funext idx
        set p := finProdEquiv (numColorings sizes n) (fiberRep irrG irrSym Μ1).dim idx
        have hidx : idx = (finProdEquiv (numColorings sizes n) (fiberRep irrG irrSym Μ1).dim).symm (p.1, p.2) :=
          ((finProdEquiv _ _).symm_apply_apply idx).symm
        rw [hidx]
        by_cases hp : p.1 = c0_idx
        · rw [hp]; exact congrFun (hF0_zero _) p.2
        · have hne_c : (coloringEnum sizes n c0_idx).val ≠ (coloringEnum sizes n p.1).val := fun heq =>
            hp ((coloringEnum sizes n).injective (Subtype.ext heq)).symm
          exact congrFun (wreathIrrep_hom_block_zero irrG hirrG_ne irrSym Λ1 Μ1 F c0_idx p.1 hne_c _) p.2
      rw [hF_emb0]
      exact linear_map_vZero ((wreathIrrep irrG irrSym Μ1).act _)
        ((wreathIrrep irrG irrSym Μ1).act_smul _)
    rw [hall0]
    funext idx; rw [vFinSum_apply]; dsimp [vZero]; exact kFinSum_zero
  · -- Different sizes: every coloring of Λ differs from every coloring of Μ
    intro v
    rw [wreathIrrep_decomp irrG irrSym Λ v, linear_map_vFinSum F.toFun F.map_add F.map_smul]
    have hall0 : (fun c_idx : Fin (numColorings Λ.sizes n) =>
        F.toFun (embedColor irrG irrSym Λ c_idx (sliceColor irrG irrSym Λ c_idx v))) = fun _ => vZero := by
      funext c_idx
      funext idx
      set p := finProdEquiv (numColorings Μ.sizes n) (fiberRep irrG irrSym Μ).dim idx
      have hidx : idx = (finProdEquiv (numColorings Μ.sizes n) (fiberRep irrG irrSym Μ).dim).symm (p.1, p.2) :=
        ((finProdEquiv _ _).symm_apply_apply idx).symm
      rw [hidx]
      have hne_c : (coloringEnum Λ.sizes n c_idx).val ≠ (coloringEnum Μ.sizes n p.1).val := by
        intro heq
        apply hsz; funext i
        rw [← (coloringEnum Λ.sizes n c_idx).property i, heq, (coloringEnum Μ.sizes n p.1).property i]
      exact congrFun (wreathIrrep_hom_block_zero irrG hirrG_ne irrSym Λ Μ F c_idx p.1 hne_c _) p.2
    rw [hall0]
    funext idx; rw [vFinSum_apply]; dsimp [vZero]; exact kFinSum_zero

/-- Endomorphisms of `V^Λ` are scalar multiples of the identity. -/
private theorem wreathIrrep_hom_scalar (irrG : Fin r → FinRep G k)
    (hirrG_ne : ∀ i j : Fin r, i ≠ j → ∀ (f : RepHom (irrG i) (irrG j)) v, f.toFun v = vZero)
    (hirrG_dim : ∀ i : Fin r, 0 < (irrG i).dim)
    (hirrG_schur : ∀ i (f : RepHom (irrG i) (irrG i)), ∃ c : k, ∀ v, f.toFun v = vSmul c v)
    (irrSym : ∀ (m : Nat), Partition m → FinRep (Equiv.Perm (Fin m)) k)
    (hirrSym_dim : ∀ m, m ≤ n → ∀ lam : Partition m, 0 < (irrSym m lam).dim)
    (hirrSym_schur : ∀ m, m ≤ n → ∀ (lam : Partition m) (f : RepHom (irrSym m lam) (irrSym m lam)),
      ∃ c : k, ∀ v, f.toFun v = vSmul c v)
    (Λ : Multipartition r n)
    (F : RepHom (wreathIrrep irrG irrSym Λ) (wreathIrrep irrG irrSym Λ)) :
    ∃ c : k, ∀ v, F.toFun v = vSmul c v := by
  have hle : ∀ i : Fin r, Λ.sizes i ≤ n := by
    intro i
    have hle' : ∀ {p : Nat} (f : Fin p → Nat) (j : Fin p), f j ≤ natFinSum f := by
      intro p; induction p with
      | zero => intro _ j; exact Fin.elim0 j
      | succ p' ihp =>
        intro f j
        refine Fin.lastCases ?_ ?_ j
        · change f (Fin.last p') ≤ natFinSum (fun i : Fin p' => f i.castSucc) + f (Fin.last p')
          omega
        · intro j0
          have h0 := ihp (fun i : Fin p' => f i.castSucc) j0
          change f j0.castSucc ≤ natFinSum (fun i : Fin p' => f i.castSucc) + f (Fin.last p')
          omega
    exact (hle' Λ.sizes i).trans (Nat.le_of_eq Λ.sum_sizes)
  set c0 := baseColor Λ.sizes Λ.sum_sizes
  set c0_idx := (coloringEnum Λ.sizes n).symm c0
  let S1 := trivRepDim Unit k (baseSRep irrSym Λ).dim
  have hfiber_g : ∀ (g : Fin n → G) (w : Fin (fiberRep irrG irrSym Λ).dim → k),
      (fiberRep irrG irrSym Λ).act (g, 1) w =
      (tensorRep (baseGRep irrG Λ) S1).act (g, ()) w := by
    intro g w; funext f; dsimp [fiberRep, tensorRep]
    congr 1; funext i; congr 1; funext j; rw [(baseSRep irrSym Λ).act_one]; rfl
  let F0 : RepHom (tensorRep (baseGRep irrG Λ) S1) (tensorRep (baseGRep irrG Λ) S1) := {
    toFun := fun w => sliceColor irrG irrSym Λ c0_idx (F.toFun (embedColor irrG irrSym Λ c0_idx w))
    map_add := fun u1 u2 => by
      funext f
      have hF : F.toFun (embedColor irrG irrSym Λ c0_idx (vAdd u1 u2)) =
          vAdd (F.toFun (embedColor irrG irrSym Λ c0_idx u1)) (F.toFun (embedColor irrG irrSym Λ c0_idx u2)) := by
        rw [← F.map_add]; congr 1; funext idx; dsimp [embedColor, vAdd]; split <;> simp
      exact congrFun hF ((finProdEquiv _ _).symm (c0_idx, f))
    map_smul := fun a u => by
      funext f
      have hF : F.toFun (embedColor irrG irrSym Λ c0_idx (vSmul a u)) =
          vSmul a (F.toFun (embedColor irrG irrSym Λ c0_idx u)) := by
        rw [← F.map_smul]; congr 1; funext idx; dsimp [embedColor, vSmul]; split <;> simp
      exact congrFun hF ((finProdEquiv _ _).symm (c0_idx, f))
    map_act := fun g u => by
      have he : embedColor irrG irrSym Λ c0_idx ((tensorRep (baseGRep irrG Λ) S1).act g u) =
          (wreathIrrep irrG irrSym Λ).act ⟨g.1, 1⟩ (embedColor irrG irrSym Λ c0_idx u) := by
        funext idx
        set p := finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim idx
        have hidx : idx = (finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim).symm (p.1, p.2) :=
          ((finProdEquiv _ _).symm_apply_apply idx).symm
        rw [hidx]
        have hs := congrFun (wreathIrrep_act_vec irrG irrSym Λ g.1 (embedColor irrG irrSym Λ c0_idx u) p.1) p.2
        change embedColor irrG irrSym Λ c0_idx ((tensorRep (baseGRep irrG Λ) S1).act g u) ((finProdEquiv _ _).symm (p.1, p.2)) =
          sliceColor irrG irrSym Λ p.1 ((wreathIrrep irrG irrSym Λ).act ⟨g.1, 1⟩ (embedColor irrG irrSym Λ c0_idx u)) p.2
        rw [hs]; dsimp [embedColor]; rw [Equiv.apply_symm_apply]
        by_cases hp : p.1 = c0_idx
        · rw [hp, if_pos rfl]
          have hsl : sliceColor irrG irrSym Λ c0_idx (embedColor irrG irrSym Λ c0_idx u) = u := by
            funext x; dsimp [sliceColor, embedColor]; rw [Equiv.apply_symm_apply, if_pos rfl]
          rw [hsl, Equiv.apply_symm_apply, canonPerm_base]
          exact (congrFun (hfiber_g g.1 u) p.2).symm
        · rw [if_neg hp]
          have hsl0 : sliceColor irrG irrSym Λ p.1 (embedColor irrG irrSym Λ c0_idx u) = vZero := by
            funext x; dsimp [sliceColor, embedColor, vZero]; rw [Equiv.apply_symm_apply, if_neg hp]
          rw [hsl0]
          exact (congrFun (linear_map_vZero ((fiberRep irrG irrSym Λ).act _)
            ((fiberRep irrG irrSym Λ).act_smul _)) p.2).symm
      change sliceColor irrG irrSym Λ c0_idx (F.toFun (embedColor irrG irrSym Λ c0_idx ((tensorRep (baseGRep irrG Λ) S1).act g u))) = _
      rw [he, F.map_act, wreathIrrep_act_vec, Equiv.apply_symm_apply, canonPerm_base]
      exact hfiber_g g.1 _
  }
  have hdim_baseG : 0 < (baseGRep irrG Λ).dim := by
    rw [baseGRep_dim]
    have hprod : ∀ {p : Nat} (f : Fin p → Nat), (∀ i, 0 < f i) → 0 < natFinProd f := by
      intro p; induction p with
      | zero => intro _ _; exact Nat.zero_lt_one
      | succ p' ihp => intro f hf; exact Nat.mul_pos (ihp _ (fun i => hf i.castSucc)) (hf (Fin.last p'))
    exact hprod _ (fun i => Nat.pow_pos (hirrG_dim i))
  have hschur_baseG : ∀ f : RepHom (baseGRep irrG Λ) (baseGRep irrG Λ), ∃ c : k, ∀ v, f.toFun v = vSmul c v :=
    piTensorRep_hom_scalar (fun t : Fin n => irrG (c0.val t))
      (fun t => hirrG_dim (c0.val t)) (fun t => hirrG_schur (c0.val t))
  rcases tensorRep_hom_factor_left (baseGRep irrG Λ) hdim_baseG hschur_baseG S1 S1 F0 with ⟨ψ0, hψ0⟩
  let a0 : Fin (baseGRep irrG Λ).dim :=
    (piTensorEquiv (fun t : Fin n => irrG (c0.val t))).symm (fun t => ⟨0, hirrG_dim (c0.val t)⟩)
  have ha0_fix : ∀ (τ : ∀ i : Fin r, Equiv.Perm (Fin (Λ.sizes i))),
      permBaseGIdx irrG Λ (blockPerm Λ.sizes Λ.sum_sizes τ) (blockPerm_color Λ.sizes Λ.sum_sizes τ) a0 = a0 := by
    intro τ
    change (piTensorEquiv (fun t => irrG (c0.val t))).symm _ = _
    congr 1; funext t
    rw [congrFun ((piTensorEquiv (fun s => irrG (c0.val s))).apply_symm_apply _) _]
    rfl
  have hact_blk : ∀ (τ : ∀ i : Fin r, Equiv.Perm (Fin (Λ.sizes i))) (w : Fin (fiberRep irrG irrSym Λ).dim → k),
      (wreathIrrep irrG irrSym Λ).act ⟨fun _ => 1, blockPerm Λ.sizes Λ.sum_sizes τ⟩
        (embedColor irrG irrSym Λ c0_idx w) =
      embedColor irrG irrSym Λ c0_idx
        ((fiberRep irrG irrSym Λ).act (1, τ)
          (permFiber irrG irrSym Λ (blockPerm Λ.sizes Λ.sum_sizes τ) (blockPerm_color Λ.sizes Λ.sum_sizes τ) w)) := by
    intro τ w; funext idx
    set p := finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim idx
    set c' := coloringEnum Λ.sizes n p.1
    have hact_c0 : actColor (blockPerm Λ.sizes Λ.sum_sizes τ)⁻¹ c0 = c0 := by
      apply Subtype.ext; funext t
      change c0.val (((blockPerm Λ.sizes Λ.sum_sizes τ)⁻¹)⁻¹ t) = c0.val t
      rw [inv_inv]; exact blockPerm_color Λ.sizes Λ.sum_sizes τ t
    by_cases hp : p.1 = c0_idx
    · have hc' : c' = c0 := by dsimp [c']; rw [hp, Equiv.apply_symm_apply]
      have hτeq : (canonPerm Λ.sizes Λ.sum_sizes c')⁻¹ * blockPerm Λ.sizes Λ.sum_sizes τ *
          canonPerm Λ.sizes Λ.sum_sizes (actColor (blockPerm Λ.sizes Λ.sum_sizes τ)⁻¹ c') = blockPerm Λ.sizes Λ.sum_sizes τ := by
        rw [hc', hact_c0, canonPerm_base, inv_one, one_mul, mul_one]
      have hblkeq : extractBlockPerm Λ.sizes Λ.sum_sizes
          ((canonPerm Λ.sizes Λ.sum_sizes c')⁻¹ * blockPerm Λ.sizes Λ.sum_sizes τ *
            canonPerm Λ.sizes Λ.sum_sizes (actColor (blockPerm Λ.sizes Λ.sum_sizes τ)⁻¹ c'))
          (cocycle_preserves_base Λ.sizes Λ.sum_sizes (blockPerm Λ.sizes Λ.sum_sizes τ) c') = τ := by
        have hcongr : ∀ (σ1 σ2 : Equiv.Perm (Fin n)) (h1 h2), σ1 = σ2 →
            extractBlockPerm Λ.sizes Λ.sum_sizes σ1 h1 = extractBlockPerm Λ.sizes Λ.sum_sizes σ2 h2 := by
          intro σ1 σ2 h1 h2 heq; subst heq; rfl
        rw [hcongr _ _ _ (blockPerm_color Λ.sizes Λ.sum_sizes τ) hτeq]
        exact extract_blockPerm Λ.sizes Λ.sum_sizes τ (blockPerm_color Λ.sizes Λ.sum_sizes τ)
      have hpfeq : ∀ u, permFiber irrG irrSym Λ
          ((canonPerm Λ.sizes Λ.sum_sizes c')⁻¹ * blockPerm Λ.sizes Λ.sum_sizes τ *
            canonPerm Λ.sizes Λ.sum_sizes (actColor (blockPerm Λ.sizes Λ.sum_sizes τ)⁻¹ c'))
          (cocycle_preserves_base Λ.sizes Λ.sum_sizes (blockPerm Λ.sizes Λ.sum_sizes τ) c') u =
          permFiber irrG irrSym Λ (blockPerm Λ.sizes Λ.sum_sizes τ) (blockPerm_color Λ.sizes Λ.sum_sizes τ) u := by
        intro u
        have hcongr : ∀ (σ1 σ2 : Equiv.Perm (Fin n)) (h1 h2), σ1 = σ2 →
            permFiber irrG irrSym Λ σ1 h1 u = permFiber irrG irrSym Λ σ2 h2 u := by
          intro σ1 σ2 h1 h2 heq; subst heq; rfl
        exact hcongr _ _ _ _ hτeq
      have hsl : (fun f => embedColor irrG irrSym Λ c0_idx w
          ((finProdEquiv _ _).symm ((coloringEnum Λ.sizes n).symm (actColor (blockPerm Λ.sizes Λ.sum_sizes τ)⁻¹ c'), f))) = w := by
        funext f; dsimp [embedColor]; rw [Equiv.apply_symm_apply, hc', hact_c0, if_pos rfl]
      change (fiberRep irrG irrSym Λ).act (1, _) (permFiber _ _ _ _ _ _) p.2 = embedColor irrG irrSym Λ c0_idx _ idx
      rw [hblkeq, hpfeq, hsl]; dsimp [embedColor]; rw [if_pos hp]
    · have hne_c : actColor (blockPerm Λ.sizes Λ.sum_sizes τ)⁻¹ c' ≠ c0 := by
        intro heq; apply hp
        have h1 := congrArg (actColor (blockPerm Λ.sizes Λ.sum_sizes τ)) (heq.trans hact_c0.symm)
        rw [← actColor_mul, ← actColor_mul, mul_inv_cancel, actColor_one, actColor_one] at h1
        apply (coloringEnum Λ.sizes n).injective; rw [Equiv.apply_symm_apply]; exact h1
      have hne_idx : (coloringEnum Λ.sizes n).symm (actColor (blockPerm Λ.sizes Λ.sum_sizes τ)⁻¹ c') ≠ c0_idx :=
        fun h => hne_c ((coloringEnum Λ.sizes n).symm.injective h)
      have hsl0 : (fun f => embedColor irrG irrSym Λ c0_idx w
          ((finProdEquiv _ _).symm ((coloringEnum Λ.sizes n).symm (actColor (blockPerm Λ.sizes Λ.sum_sizes τ)⁻¹ c'), f))) = vZero := by
        funext f; dsimp [embedColor, vZero]; rw [Equiv.apply_symm_apply, if_neg hne_idx]
      have hpf0 : ∀ (σ : Equiv.Perm (Fin n)) (hσ), permFiber irrG irrSym Λ σ hσ vZero = vZero :=
        fun _ _ => rfl
      change (fiberRep irrG irrSym Λ).act _ (permFiber _ _ _ _ _ _) p.2 = embedColor irrG irrSym Λ c0_idx _ idx
      rw [hsl0, hpf0]
      rw [linear_map_vZero ((fiberRep irrG irrSym Λ).act _)
        ((fiberRep irrG irrSym Λ).act_smul _)]
      dsimp [embedColor, vZero]; rw [if_neg hp]
  have hF_emb : ∀ w0 : Fin (fiberRep irrG irrSym Λ).dim → k,
      F.toFun (embedColor irrG irrSym Λ c0_idx w0) =
      embedColor irrG irrSym Λ c0_idx (F0.toFun w0) := by
    intro w0; funext idx
    set p := finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim idx
    dsimp [embedColor]
    by_cases hp : p.1 = c0_idx
    · rw [if_pos hp]
      have hidx : idx = (finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim).symm (c0_idx, p.2) := by
        rw [← hp]; exact ((finProdEquiv _ _).symm_apply_apply idx).symm
      rw [hidx]; dsimp [F0, sliceColor]; rw [Equiv.apply_symm_apply]
    · rw [if_neg hp]
      have hne_c : (coloringEnum Λ.sizes n c0_idx).val ≠ (coloringEnum Λ.sizes n p.1).val := fun heq =>
        hp ((coloringEnum Λ.sizes n).injective (Subtype.ext heq)).symm
      have h0 := congrFun (wreathIrrep_hom_block_zero irrG hirrG_ne irrSym Λ Λ F c0_idx p.1 hne_c w0) p.2
      have hidx : idx = (finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim).symm (p.1, p.2) :=
        ((finProdEquiv _ _).symm_apply_apply idx).symm
      rw [hidx]; exact h0
  let ψ : RepHom (baseSRep irrSym Λ) (baseSRep irrSym Λ) := {
    toFun := ψ0.toFun
    map_add := ψ0.map_add
    map_smul := ψ0.map_smul
    map_act := fun τ u => by
      funext j2
      let mkW : (Fin (baseSRep irrSym Λ).dim → k) → (Fin (fiberRep irrG irrSym Λ).dim → k) :=
        fun u' f => if (finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim f).1 = a0 then
          u' (finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim f).2 else 0
      have hpf_w : ∀ u', permFiber irrG irrSym Λ (blockPerm Λ.sizes Λ.sum_sizes τ) (blockPerm_color Λ.sizes Λ.sum_sizes τ) (mkW u') = mkW u' := by
        intro u'; funext f; dsimp [permFiber, mkW]; rw [Equiv.apply_symm_apply]
        by_cases h1 : (finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim f).1 = a0
        · rw [h1, ha0_fix, if_pos rfl]
        · have h2 : permBaseGIdx irrG Λ (blockPerm Λ.sizes Λ.sum_sizes τ) (blockPerm_color Λ.sizes Λ.sum_sizes τ)
              (finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim f).1 ≠ a0 := fun heq =>
            h1 ((permBaseGIdx irrG Λ (blockPerm Λ.sizes Λ.sum_sizes τ) (blockPerm_color Λ.sizes Λ.sum_sizes τ)).injective (heq.trans (ha0_fix τ).symm))
          rw [if_neg h1, if_neg h2]
      have hfiber_w : ∀ u', (fiberRep irrG irrSym Λ).act (1, τ) (mkW u') = mkW ((baseSRep irrSym Λ).act τ u') := by
        intro u'; funext f
        set p := finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim f
        dsimp [fiberRep, tensorRep, mkW]
        have hG1 : ∀ a : Fin (baseGRep irrG Λ).dim, (baseGRep irrG Λ).act 1 (stdBasis a) p.1 = if a = p.1 then 1 else 0 := by
          intro a; rw [(baseGRep irrG Λ).act_one]; dsimp [stdBasis]
          by_cases ha : a = p.1
          · subst ha; simp
          · rw [if_neg (Ne.symm ha), if_neg ha]
        have houter : (fun a : Fin (baseGRep irrG Λ).dim =>
            kFinSum (fun j : Fin (baseSRep irrSym Λ).dim =>
              (baseGRep irrG Λ).act 1 (stdBasis a) p.1 * (baseSRep irrSym Λ).act τ (stdBasis j) p.2 *
              (if (finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim
                ((finProdEquiv _ _).symm (a, j))).1 = a0 then
                u' (finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim ((finProdEquiv _ _).symm (a, j))).2 else 0))) =
            fun a => if a = p.1 then
              (if a = a0 then kFinSum (fun j => (baseSRep irrSym Λ).act τ (stdBasis j) p.2 * u' j) else 0) else 0 := by
          funext a; rw [hG1 a]
          by_cases ha : a = p.1
          · simp only [if_pos ha]
            by_cases ha0 : a = a0
            · simp only [if_pos ha0]; congr 1; funext j; rw [Equiv.apply_symm_apply, if_pos ha0, one_mul]
            · simp only [if_neg ha0]
              trans (kFinSum (fun _ : Fin (baseSRep irrSym Λ).dim => (0 : k)))
              · congr 1; funext j; rw [Equiv.apply_symm_apply, if_neg ha0, mul_zero]
              · exact kFinSum_zero
          · simp only [if_neg ha]
            trans (kFinSum (fun _ : Fin (baseSRep irrSym Λ).dim => (0 : k)))
            · congr 1; funext j; rw [zero_mul, zero_mul]
            · exact kFinSum_zero
        rw [houter, kFinSum_ite_eq]
        by_cases hp1 : p.1 = a0
        · rw [if_pos hp1, if_pos hp1]; exact (rep_act_expand (baseSRep irrSym Λ) τ u' p.2).symm
        · rw [if_neg hp1, if_neg hp1]
      have hF0_w : ∀ u', F0.toFun (mkW u') = mkW (ψ0.toFun u') := by
        intro u'; funext f; rw [hψ0 (mkW u') f]
        set p := finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim f
        dsimp [mkW]
        by_cases hp : p.1 = a0
        · rw [if_pos hp]
          have harg : (fun j1 => if (finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim
              ((finProdEquiv _ _).symm (p.1, j1))).1 = a0 then
                u' (finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim ((finProdEquiv _ _).symm (p.1, j1))).2 else 0) = u' := by
            funext j1; rw [Equiv.apply_symm_apply, if_pos hp]
          exact congrFun (congrArg ψ0.toFun harg) p.2
        · rw [if_neg hp]
          have harg : (fun j1 => if (finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim
              ((finProdEquiv _ _).symm (p.1, j1))).1 = a0 then
                u' (finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim ((finProdEquiv _ _).symm (p.1, j1))).2 else 0) = vZero := by
            funext j1; dsimp [vZero]; rw [Equiv.apply_symm_apply, if_neg hp]
          exact (congrFun (congrArg ψ0.toFun harg) p.2).trans (congrFun (linear_map_vZero ψ0.toFun ψ0.map_smul) p.2)
      have heq := F.map_act ⟨fun _ => 1, blockPerm Λ.sizes Λ.sum_sizes τ⟩ (embedColor irrG irrSym Λ c0_idx (mkW u))
      rw [hact_blk τ (mkW u), hpf_w u, hfiber_w u, hF_emb, hF_emb, hF0_w, hF0_w,
          hact_blk τ (mkW (ψ0.toFun u)), hpf_w (ψ0.toFun u), hfiber_w (ψ0.toFun u)] at heq
      have heval := congrFun heq
        ((finProdEquiv (numColorings Λ.sizes n) (fiberRep irrG irrSym Λ).dim).symm
          (c0_idx, (finProdEquiv (baseGRep irrG Λ).dim (baseSRep irrSym Λ).dim).symm (a0, j2)))
      dsimp [embedColor, mkW] at heval
      rw [Equiv.apply_symm_apply, if_pos rfl, if_pos rfl, Equiv.apply_symm_apply, if_pos rfl, if_pos rfl] at heval
      exact heval
  }
  rcases piTensorRep_hom_scalar (fun i : Fin r => irrSym (Λ.sizes i) (Λ.diags i))
      (fun i => hirrSym_dim (Λ.sizes i) (hle i) (Λ.diags i))
      (fun i => hirrSym_schur (Λ.sizes i) (hle i) (Λ.diags i)) ψ with ⟨c_sc, hc_sc⟩
  have hF0_sc : ∀ w : Fin (fiberRep irrG irrSym Λ).dim → k, F0.toFun w = vSmul c_sc w := by
    intro w; funext f; rw [hψ0 w f]
    refine (congrFun (hc_sc (fun j1 => w ((finProdEquiv (baseGRep irrG Λ).dim S1.dim).symm
      ((finProdEquiv (baseGRep irrG Λ).dim S1.dim f).1, j1))))
      (finProdEquiv (baseGRep irrG Λ).dim S1.dim f).2).trans ?_
    dsimp [vSmul]
    congr 1; exact congrArg w ((finProdEquiv (baseGRep irrG Λ).dim S1.dim).symm_apply_apply f)
  refine ⟨c_sc, fun v => ?_⟩
  rw [wreathIrrep_decomp irrG irrSym Λ v, linear_map_vFinSum F.toFun F.map_add F.map_smul, ← vFinSum_smul]
  congr 1; funext c_idx
  rw [← wreathIrrep_act_canonPerm irrG irrSym Λ c_idx, F.map_act, hF_emb, hF0_sc]
  have hem : embedColor irrG irrSym Λ c0_idx (vSmul c_sc (sliceColor irrG irrSym Λ c_idx v)) =
      vSmul c_sc (embedColor irrG irrSym Λ c0_idx (sliceColor irrG irrSym Λ c_idx v)) := by
    funext idx; dsimp [embedColor, vSmul]; split <;> simp
  rw [hem, (wreathIrrep irrG irrSym Λ).act_smul]

/-- Irreducibility of `V^Λ` via Maschke + Schur converse. -/
private theorem wreathIrrep_isIrrep {ordG : Nat} (eG : Fin ordG ≃ G)
    (hchar : ∀ m : Nat, (m : k) = 0 → m = 0)
    (irrG : Fin r → FinRep G k)
    (hirrG_ne : ∀ i j : Fin r, i ≠ j → ∀ (f : RepHom (irrG i) (irrG j)) v, f.toFun v = vZero)
    (hirrG_dim : ∀ i : Fin r, 0 < (irrG i).dim)
    (hirrG_schur : ∀ i (f : RepHom (irrG i) (irrG i)), ∃ c : k, ∀ v, f.toFun v = vSmul c v)
    (irrSym : ∀ (m : Nat), Partition m → FinRep (Equiv.Perm (Fin m)) k)
    (hirrSym_dim : ∀ m, m ≤ n → ∀ lam : Partition m, 0 < (irrSym m lam).dim)
    (hirrSym_schur : ∀ m, m ≤ n → ∀ (lam : Partition m) (f : RepHom (irrSym m lam) (irrSym m lam)),
      ∃ c : k, ∀ v, f.toFun v = vSmul c v)
    (Λ : Multipartition r n) :
    IsIrrep (wreathIrrep irrG irrSym Λ) := by
  have hdim_pos : 0 < (wreathIrrep irrG irrSym Λ).dim := by
    have hnum_pos : 0 < numColorings Λ.sizes n := by
      have hmem := mem_coloringList Λ.sizes n (baseColor Λ.sizes Λ.sum_sizes)
      exact List.length_pos_of_mem hmem
    have hle : ∀ i : Fin r, Λ.sizes i ≤ n := by
      intro i
      have hle' : ∀ {p : Nat} (f : Fin p → Nat) (j : Fin p), f j ≤ natFinSum f := by
        intro p; induction p with
        | zero => intro _ j; exact Fin.elim0 j
        | succ p' ihp =>
          intro f j; refine Fin.lastCases ?_ ?_ j
          · change f (Fin.last p') ≤ natFinSum (fun i : Fin p' => f i.castSucc) + f (Fin.last p'); omega
          · intro j0; have h0 := ihp (fun i : Fin p' => f i.castSucc) j0
            change f j0.castSucc ≤ natFinSum (fun i : Fin p' => f i.castSucc) + f (Fin.last p'); omega
      exact (hle' Λ.sizes i).trans (Nat.le_of_eq Λ.sum_sizes)
    have hprod_pos : ∀ {p : Nat} (f : Fin p → Nat), (∀ i, 0 < f i) → 0 < natFinProd f := by
      intro p; induction p with
      | zero => intro _ _; exact Nat.zero_lt_one
      | succ p' ihp => intro f hf; exact Nat.mul_pos (ihp _ (fun i => hf i.castSucc)) (hf (Fin.last p'))
    have hG_pos : 0 < (baseGRep irrG Λ).dim := by
      rw [baseGRep_dim]; exact hprod_pos _ (fun i => Nat.pow_pos (hirrG_dim i))
    have hS_pos : 0 < (baseSRep irrSym Λ).dim := by
      rw [baseSRep_dim]; exact hprod_pos _ (fun i => hirrSym_dim (Λ.sizes i) (hle i) (Λ.diags i))
    exact Nat.mul_pos hnum_pos (Nat.mul_pos hG_pos hS_pos)
  exact isIrrep_of_end_scalar (wreathEnum eG n) hchar (wreathIrrep irrG irrSym Λ) hdim_pos
    (wreathIrrep_hom_scalar irrG hirrG_ne hirrG_dim hirrG_schur irrSym hirrSym_dim hirrSym_schur Λ)

end SchurIntertwiner


section CompletenessAndMain

variable {G : Type} [Group G] {k : Type} [Field k]

/-! ### Part 5a: Complete Multipartition Enumeration & Sum of Squares -/

private def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: t => if a ∈ t then dedupList t else a :: dedupList t

private theorem mem_dedupList {α : Type} [DecidableEq α] (l : List α) (x : α) :
    x ∈ dedupList l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons a t ih =>
    dsimp [dedupList]
    by_cases h : a ∈ t
    · rw [if_pos h, ih]
      constructor
      · intro hx; exact List.mem_cons_of_mem a hx
      · intro hx
        rcases List.mem_cons.mp hx with rfl | ht
        · exact h
        · exact ht
    · rw [if_neg h, List.mem_cons, List.mem_cons, ih]

private theorem nodup_dedupList {α : Type} [DecidableEq α] (l : List α) :
    (dedupList l).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    dsimp [dedupList]
    by_cases h : a ∈ t
    · rw [if_pos h]; exact ih
    · rw [if_neg h, List.nodup_cons]
      exact ⟨fun hm => h ((mem_dedupList t a).mp hm), ih⟩

private instance instDecidableEqFinNat {r : Nat} : DecidableEq (Fin r → Nat) :=
  fun f g =>
    if h : ∀ i : Fin r, f i = g i then
      isTrue (funext h)
    else
      isFalse (fun hfg => h (fun i => congrFun hfg i))

private def sizeList (r n : Nat) : List { sizes : Fin r → Nat // natFinSum sizes = n } :=
  (dedupList ((allFuns n r).map countColor)).filterMap (fun sz =>
    if h : natFinSum sz = n then some ⟨sz, h⟩ else none)

private theorem mem_sizeList (r n : Nat) (sz : { sizes : Fin r → Nat // natFinSum sizes = n }) :
    sz ∈ sizeList r n := by
  dsimp [sizeList]
  rw [List.mem_filterMap]
  refine ⟨sz.val, ?_, ?_⟩
  · rw [mem_dedupList, List.mem_map]
    refine ⟨(baseColor sz.val sz.property).val, mem_allFuns n r _, ?_⟩
    funext i; exact (baseColor sz.val sz.property).property i
  · rw [dif_pos sz.property]

private theorem nodup_sizeList (r n : Nat) : (sizeList r n).Nodup := by
  dsimp [sizeList]
  have hgen : ∀ (l : List (Fin r → Nat)), l.Nodup →
      (l.filterMap (fun sz => if h : natFinSum sz = n then some (⟨sz, h⟩ : { sizes : Fin r → Nat // natFinSum sizes = n }) else none)).Nodup := by
    intro l hl
    induction l with
    | nil => exact List.Pairwise.nil
    | cons a t ih =>
      have ha : a ∉ t := (List.nodup_cons.mp hl).1
      have ht : t.Nodup := (List.nodup_cons.mp hl).2
      dsimp [List.filterMap]
      split
      · exact ih ht
      · rw [List.nodup_cons]
        refine ⟨fun hmem => ?_, ih ht⟩
        rw [List.mem_filterMap] at hmem
        rcases hmem with ⟨b, hbt, hEq⟩
        split at hEq
        · cases hEq
          rename_i hb heq_a
          split at heq_a
          · cases heq_a; exact ha hbt
          · cases heq_a
        · cases hEq
  exact hgen _ (nodup_dedupList _)

private def piList : ∀ {r : Nat} {α : Fin r → Type},
    (∀ i : Fin r, List (α i)) → List (∀ i : Fin r, α i)
  | 0, _, _ => [fun i => Fin.elim0 i]
  | r + 1, _, ls =>
    (piList (fun i : Fin r => ls i.castSucc)).flatMap (fun f =>
      (ls (Fin.last r)).map (fun x => Fin.lastCases x f))

private theorem mem_piList : ∀ {r : Nat} {α : Fin r → Type}
    (ls : ∀ i : Fin r, List (α i)) (d : ∀ i : Fin r, α i),
    (∀ i, d i ∈ ls i) → d ∈ piList ls
  | 0, _, _, d, _ => by
    simp only [piList, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | r + 1, _, ls, d, hd => by
    simp only [piList, List.mem_flatMap, List.mem_map]
    refine ⟨fun i : Fin r => d i.castSucc, mem_piList _ _ (fun i => hd i.castSucc),
      d (Fin.last r), hd (Fin.last r), ?_⟩
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hl : l.Nodup) (hf : ∀ x y, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    have hnot : a ∉ t := (List.nodup_cons.mp hl).1
    have ht : t.Nodup := (List.nodup_cons.mp hl).2
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih ht⟩
    rcases List.mem_map.mp hmem with ⟨b, hb, hab⟩
    exact hnot (hf b a hab ▸ hb)

private theorem nodup_piList : ∀ {r : Nat} {α : Fin r → Type}
    (ls : ∀ i : Fin r, List (α i)),
    (∀ i, (ls i).Nodup) → (piList ls).Nodup
  | 0, _, _, _ => List.Pairwise.cons (fun _ h => absurd h List.not_mem_nil) List.Pairwise.nil
  | r + 1, _, ls, hnd => by
    dsimp [piList]
    refine nodup_flatMap_of_disjoint _ _ (nodup_piList _ (fun i => hnd i.castSucc)) ?_ ?_
    · intro f _
      exact nodup_map_of_inj (hnd (Fin.last r)) (fun x y hxy => by
        have h := congrFun hxy (Fin.last r)
        simpa using h)
    · intro f _ g _ hfg y hyf hyg
      rw [List.mem_map] at hyf hyg
      rcases hyf with ⟨x1, _, rfl⟩
      rcases hyg with ⟨x2, _, hEq⟩
      apply hfg; funext i
      have h := congrFun hEq i.castSucc
      simpa using h.symm

private theorem list_sum_map_mul_left {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem list_sum_map_mul_right {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

private theorem list_sum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem piList_sum_prod : ∀ {r : Nat} {α : Fin r → Type}
    (ls : ∀ i : Fin r, List (α i)) (w : ∀ i : Fin r, α i → Nat),
    ((piList ls).map (fun d => natFinProd (fun i => w i (d i)))).sum =
      natFinProd (fun i => ((ls i).map (w i)).sum)
  | 0, _, _, _ => by simp [piList, natFinProd]
  | r + 1, α, ls, w => by
    dsimp [piList]
    rw [list_sum_flatMap]
    have hinner : ∀ f : (i : Fin r) → α i.castSucc,
        (((ls (Fin.last r)).map (fun x : α (Fin.last r) => (Fin.lastCases x f : (i : Fin (r + 1)) → α i))).map
          (fun d => natFinProd (fun i => w i (d i)))).sum =
        natFinProd (fun i : Fin r => w i.castSucc (f i)) *
          ((ls (Fin.last r)).map (w (Fin.last r))).sum := by
      intro f
      rw [List.map_map]
      have hfn : ((fun d => natFinProd (fun i => w i (d i))) ∘
          (fun x : α (Fin.last r) => (Fin.lastCases x f : (i : Fin (r + 1)) → α i))) =
          fun x => natFinProd (fun i : Fin r => w i.castSucc (f i)) * w (Fin.last r) x := by
        funext x
        dsimp [Function.comp, natFinProd]
        congr 1
        · congr 1; funext i; simp
        · simp
      rw [hfn, list_sum_map_mul_left]
    have hmap : (piList (fun i : Fin r => ls i.castSucc)).map
        (fun f => (((ls (Fin.last r)).map (fun x : α (Fin.last r) => (Fin.lastCases x f : (i : Fin (r + 1)) → α i))).map
          (fun d => natFinProd (fun i => w i (d i)))).sum) =
        (piList (fun i : Fin r => ls i.castSucc)).map
          (fun f => natFinProd (fun i : Fin r => w i.castSucc (f i)) *
            ((ls (Fin.last r)).map (w (Fin.last r))).sum) := by
      exact List.map_congr_left (fun f _ => hinner f)
    rw [hmap, list_sum_map_mul_right, piList_sum_prod]
    rfl

private theorem list_sum_finRange {r : Nat} (w : Fin r → Nat) :
    ((List.finRange r).map w).sum = natFinSum w := by
  induction r with
  | zero => simp [natFinSum]
  | succ m ih =>
    rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_map]
    simp only [List.map_singleton, List.sum_singleton]
    have h0 := ih (fun i : Fin m => w i.castSucc)
    change ((List.finRange m).map (fun i : Fin m => w i.castSucc)).sum + w (Fin.last m) =
      natFinSum (fun i : Fin m => w i.castSucc) + w (Fin.last m)
    rw [h0]

private theorem allFuns_sum_prod : ∀ {n r : Nat} (w : Fin r → Nat),
    ((allFuns n r).map (fun f => natFinProd (fun t : Fin n => w (f t)))).sum =
      (natFinSum w) ^ n
  | 0, _, _ => by simp [allFuns, natFinProd]
  | m + 1, r, w => by
    dsimp [allFuns]
    rw [list_sum_flatMap]
    have hinner : ∀ f : Fin m → Fin r,
        (((List.finRange r).map (fun x : Fin r => (Fin.lastCases x f : Fin (m + 1) → Fin r))).map
          (fun g => natFinProd (fun t : Fin (m + 1) => w (g t)))).sum =
        natFinProd (fun t : Fin m => w (f t)) * natFinSum w := by
      intro f
      rw [List.map_map]
      have hfn : ((fun g => natFinProd (fun t : Fin (m + 1) => w (g t))) ∘
          (fun x : Fin r => (Fin.lastCases x f : Fin (m + 1) → Fin r))) =
          fun x => natFinProd (fun t : Fin m => w (f t)) * w x := by
        funext x
        dsimp [Function.comp, natFinProd]
        congr 1
        · congr 1; funext t; simp
        · simp
      rw [hfn, list_sum_map_mul_left, list_sum_finRange]
    have hmap : (allFuns m r).map
        (fun f => (((List.finRange r).map (fun x : Fin r => (Fin.lastCases x f : Fin (m + 1) → Fin r))).map
          (fun g => natFinProd (fun t : Fin (m + 1) => w (g t)))).sum) =
        (allFuns m r).map (fun f => natFinProd (fun t : Fin m => w (f t)) * natFinSum w) :=
      List.map_congr_left (fun f _ => hinner f)
    rw [hmap, list_sum_map_mul_right, allFuns_sum_prod, Nat.pow_succ]

private theorem natFinProd_pow_countColor : ∀ {n r : Nat} (w : Fin r → Nat) (f : Fin n → Fin r),
    natFinProd (fun t : Fin n => w (f t)) = natFinProd (fun i : Fin r => w i ^ (countColor f i))
  | 0, r, w, f => by
    have h1 : ∀ {p : Nat} (g : Fin p → Nat), (∀ i, g i = 1) → natFinProd g = 1 := by
      intro p; induction p with
      | zero => intro _ _; rfl
      | succ p' ih =>
        intro g hg
        change natFinProd (fun i : Fin p' => g i.castSucc) * g (Fin.last p') = 1
        rw [ih _ (fun i => hg i.castSucc), hg (Fin.last p'), Nat.mul_one]
    exact (h1 (fun i => w i ^ countColor f i) (fun _ => rfl)).symm
  | m + 1, r, w, f => by
    change natFinProd (fun t : Fin m => w (f t.castSucc)) * w (f (Fin.last m)) =
      natFinProd (fun i : Fin r => w i ^ (countColor f i))
    rw [natFinProd_pow_countColor w (fun t : Fin m => f t.castSucc)]
    have hcc : ∀ i : Fin r, countColor f i =
        countColor (fun t : Fin m => f t.castSucc) i + (if f (Fin.last m) = i then 1 else 0) := by
      intro i; rfl
    have hpow : (fun i : Fin r => w i ^ countColor f i) =
        fun i : Fin r => w i ^ countColor (fun t : Fin m => f t.castSucc) i *
          (if f (Fin.last m) = i then w i else 1) := by
      funext i; rw [hcc i, Nat.pow_add]
      by_cases hi : f (Fin.last m) = i
      · rw [if_pos hi, if_pos hi, Nat.pow_one]
      · rw [if_neg hi, if_neg hi, Nat.pow_zero]
    rw [hpow, natFinProd_mul]
    congr 1
    have hite : ∀ {p : Nat} (a : Fin p) (g : Fin p → Nat),
        natFinProd (fun i : Fin p => if a = i then g i else 1) = g a := by
      intro p; induction p with
      | zero => intro a; exact Fin.elim0 a
      | succ p' ih =>
        intro a g
        refine Fin.lastCases ?_ ?_ a
        · change natFinProd (fun i : Fin p' => if Fin.last p' = i.castSucc then g i.castSucc else 1) *
            (if Fin.last p' = Fin.last p' then g (Fin.last p') else 1) = g (Fin.last p')
          rw [if_pos rfl]
          have h1 : ∀ {q : Nat} (h : Fin q → Nat), (∀ i, h i = 1) → natFinProd h = 1 := by
            intro q; induction q with
            | zero => intro _ _; rfl
            | succ q' ihq =>
              intro h hh
              change natFinProd (fun i : Fin q' => h i.castSucc) * h (Fin.last q') = 1
              rw [ihq _ (fun i => hh i.castSucc), hh (Fin.last q'), Nat.mul_one]
          rw [h1 _ (fun i => if_neg (fun h => Nat.ne_of_lt i.is_lt (congrArg Fin.val h.symm))), Nat.one_mul]
        · intro a0
          change natFinProd (fun i : Fin p' => if a0.castSucc = i.castSucc then g i.castSucc else 1) *
            (if a0.castSucc = Fin.last p' then g (Fin.last p') else 1) = g a0.castSucc
          rw [if_neg (fun h => Nat.ne_of_lt a0.is_lt (congrArg Fin.val h)), Nat.mul_one]
          have hfn : (fun i : Fin p' => if a0.castSucc = i.castSucc then g i.castSucc else 1) =
              fun i : Fin p' => if a0 = i then g i.castSucc else 1 := by
            funext i
            by_cases h : a0 = i
            · subst h; simp
            · rw [if_neg h, if_neg (fun h' => h (Fin.castSucc_inj.mp h'))]
          rw [hfn]; exact ih a0 (fun i => g i.castSucc)
    exact (hite (f (Fin.last m)) w).symm

private theorem list_sum_partition {α β : Type} [DecidableEq β]
    (xs : List α) (bs : List β) (hbs : bs.Nodup) (key : α → β) (hmem : ∀ x ∈ xs, key x ∈ bs)
    (val : α → Nat) :
    (xs.map val).sum = (bs.map (fun b => ((xs.filter (fun x => decide (key x = b))).map val).sum)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.filter_nil]
    have h0 : ∀ (l : List β), (l.map (fun _ => (0 : Nat))).sum = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons _ t ih => simp [ih]
    exact (h0 bs).symm
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun x hx => hmem x (List.mem_cons_of_mem a hx))]
    have hka : key a ∈ bs := hmem a (List.mem_cons_self ..)
    have hstep : ∀ (l : List β), l.Nodup → key a ∈ l →
        val a + (l.map (fun b => ((t.filter (fun x => decide (key x = b))).map val).sum)).sum =
        (l.map (fun b => (((a :: t).filter (fun x => decide (key x = b))).map val).sum)).sum := by
      intro l hl hkl
      induction l with
      | nil => cases hkl
      | cons b0 bt ihb =>
        have hb0_not : b0 ∉ bt := (List.nodup_cons.mp hl).1
        have hbt : bt.Nodup := (List.nodup_cons.mp hl).2
        simp only [List.map_cons, List.sum_cons]
        by_cases hEq : key a = b0
        · have hflt : (a :: t).filter (fun x => decide (key x = b0)) = a :: (t.filter (fun x => decide (key x = b0))) := by
            simp [hEq]
          rw [hflt, List.map_cons, List.sum_cons]
          have hrest : bt.map (fun b => (((a :: t).filter (fun x => decide (key x = b))).map val).sum) =
              bt.map (fun b => ((t.filter (fun x => decide (key x = b))).map val).sum) := by
            refine List.map_congr_left (fun b hb => ?_)
            have hne : key a ≠ b := by rw [hEq]; exact fun h => hb0_not (h ▸ hb)
            simp [hne]
          rw [hrest, Nat.add_assoc]
        · have hflt : (a :: t).filter (fun x => decide (key x = b0)) = t.filter (fun x => decide (key x = b0)) := by
            simp [hEq]
          rw [hflt]
          have hmem_bt : key a ∈ bt := by
            rcases List.mem_cons.mp hkl with h | h
            · exact absurd h hEq
            · exact h
          rw [Nat.add_left_comm, ihb hbt hmem_bt]
    exact hstep bs hbs hka

private theorem filter_allFuns_length {r n : Nat} (sizes : Fin r → Nat) :
    ((allFuns n r).filter (fun f => decide (countColor f = sizes))).length = numColorings sizes n := by
  dsimp [numColorings, coloringList]
  have hgen : ∀ (l : List (Fin n → Fin r)),
      (l.filter (fun f => decide (countColor f = sizes))).length =
      (l.filterMap (fun f => if h : ∀ i : Fin r, countColor f i = sizes i then some (⟨f, h⟩ : Coloring sizes n) else none)).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      dsimp [List.filter, List.filterMap]
      by_cases h : ∀ i : Fin r, countColor a i = sizes i
      · have heq : countColor a = sizes := funext h
        simp [heq, h, ih]
      · have hne : countColor a ≠ sizes := fun heq => h (fun i => congrFun heq i)
        simp [hne, h, ih]
  exact hgen (allFuns n r)

private theorem sizeList_multinomial_sum {r n : Nat} (w : Fin r → Nat) :
    ((sizeList r n).map (fun sz => numColorings sz.val n * natFinProd (fun i => w i ^ sz.val i))).sum =
      (natFinSum w) ^ n := by
  rw [← allFuns_sum_prod w]
  have hmap_eq : (allFuns n r).map (fun f => natFinProd (fun t : Fin n => w (f t))) =
      (allFuns n r).map (fun f => natFinProd (fun i : Fin r => w i ^ countColor f i)) :=
    List.map_congr_left (fun f _ => natFinProd_pow_countColor w f)
  rw [hmap_eq]
  have hpart := list_sum_partition (allFuns n r) (sizeList r n) (nodup_sizeList r n)
    (fun f => ⟨countColor f, countColor_sum f⟩)
    (fun f _ => mem_sizeList r n ⟨countColor f, countColor_sum f⟩)
    (fun f => natFinProd (fun i : Fin r => w i ^ countColor f i))
  rw [hpart]
  congr 1
  refine List.map_congr_left (fun sz _ => ?_)
  have hflt_eq : (allFuns n r).filter (fun f => decide ((⟨countColor f, countColor_sum f⟩ : { s : Fin r → Nat // natFinSum s = n }) = sz)) =
      (allFuns n r).filter (fun f => decide (countColor f = sz.val)) := by
    congr 1; funext f
    by_cases h : countColor f = sz.val
    · have hsub : (⟨countColor f, countColor_sum f⟩ : { s : Fin r → Nat // natFinSum s = n }) = sz := Subtype.ext h
      rw [decide_eq_true hsub, decide_eq_true h]
    · have hsub : (⟨countColor f, countColor_sum f⟩ : { s : Fin r → Nat // natFinSum s = n }) ≠ sz := fun heq => h (congrArg Subtype.val heq)
      rw [decide_eq_false hsub, decide_eq_false h]
  rw [hflt_eq]
  have hconst : (((allFuns n r).filter (fun f => decide (countColor f = sz.val))).map
      (fun f => natFinProd (fun i : Fin r => w i ^ countColor f i))).sum =
      ((allFuns n r).filter (fun f => decide (countColor f = sz.val))).length *
        natFinProd (fun i : Fin r => w i ^ sz.val i) := by
    have hgen : ∀ (l : List (Fin n → Fin r)) (c : Nat) (g : (Fin n → Fin r) → Nat),
        (∀ x ∈ l, g x = c) → (l.map g).sum = l.length * c := by
      intro l c g hg
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons,
          hg a (List.mem_cons_self ..), ih (fun x hx => hg x (List.mem_cons_of_mem a hx))]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    refine hgen _ _ _ (fun f hf => ?_)
    have hfeq : countColor f = sz.val := of_decide_eq_true (List.mem_filter.mp hf).2
    rw [hfeq]
  rw [hconst, filter_allFuns_length]

private theorem wreathIrrep_complete_list {ordG r n : Nat}
    (irrG : Fin r → FinRep G k)
    (hirrG_sum : natFinSum (fun i => (irrG i).dim * (irrG i).dim) = ordG)
    (irrSym : ∀ (m : Nat), Partition m → FinRep (Equiv.Perm (Fin m)) k)
    (hirrSym_list : ∀ m, m ≤ n → ∃ l : List (Partition m),
      l.Nodup ∧ (∀ lam : Partition m, lam ∈ l) ∧
      (l.map (fun lam => (irrSym m lam).dim * (irrSym m lam).dim)).sum = natFact m) :
    ∃ L : List (Multipartition r n),
      L.Nodup ∧ (∀ Λ : Multipartition r n, Λ ∈ L) ∧
      (L.map (fun Λ => (wreathIrrep irrG irrSym Λ).dim * (wreathIrrep irrG irrSym Λ).dim)).sum =
        ordG ^ n * natFact n := by
  have hle : ∀ (sz : { sizes : Fin r → Nat // natFinSum sizes = n }) (i : Fin r), sz.val i ≤ n := by
    intro sz i
    have hle' : ∀ {p : Nat} (f : Fin p → Nat) (j : Fin p), f j ≤ natFinSum f := by
      intro p; induction p with
      | zero => intro _ j; exact Fin.elim0 j
      | succ p' ihp =>
        intro f j; refine Fin.lastCases ?_ ?_ j
        · change f (Fin.last p') ≤ natFinSum (fun i : Fin p' => f i.castSucc) + f (Fin.last p'); omega
        · intro j0; have h0 := ihp (fun i : Fin p' => f i.castSucc) j0
          change f j0.castSucc ≤ natFinSum (fun i : Fin p' => f i.castSucc) + f (Fin.last p'); omega
    exact (hle' sz.val i).trans (Nat.le_of_eq sz.property)
  let lsSym : ∀ (m : Nat), m ≤ n → List (Partition m) := fun m hm => Classical.choose (hirrSym_list m hm)
  have hlsSym_nd : ∀ m hm, (lsSym m hm).Nodup := fun m hm => (Classical.choose_spec (hirrSym_list m hm)).1
  have hlsSym_mem : ∀ m hm lam, lam ∈ lsSym m hm := fun m hm => (Classical.choose_spec (hirrSym_list m hm)).2.1
  have hlsSym_sum : ∀ m hm, ((lsSym m hm).map (fun lam => (irrSym m lam).dim * (irrSym m lam).dim)).sum = natFact m :=
    fun m hm => (Classical.choose_spec (hirrSym_list m hm)).2.2
  let L : List (Multipartition r n) :=
    (sizeList r n).flatMap (fun sz =>
      (piList (fun i : Fin r => lsSym (sz.val i) (hle sz i))).map (fun d =>
        Multipartition.mk sz.val sz.property d))
  refine ⟨L, ?_, ?_, ?_⟩
  · -- Nodup
    refine nodup_flatMap_of_disjoint _ _ (nodup_sizeList r n) ?_ ?_
    · intro sz _
      exact nodup_map_of_inj (nodup_piList _ (fun i => hlsSym_nd (sz.val i) (hle sz i))) (fun d1 d2 hEq => by cases hEq; rfl)
    · intro sz1 _ sz2 _ hne Λ h1 h2
      rw [List.mem_map] at h1 h2
      rcases h1 with ⟨d1, _, rfl⟩
      rcases h2 with ⟨d2, _, hEq⟩
      apply hne; apply Subtype.ext
      exact (congrArg Multipartition.sizes hEq).symm
  · -- Completeness
    intro Λ
    dsimp [L]
    rw [List.mem_flatMap]
    refine ⟨⟨Λ.sizes, Λ.sum_sizes⟩, mem_sizeList r n ⟨Λ.sizes, Λ.sum_sizes⟩, ?_⟩
    rw [List.mem_map]
    refine ⟨Λ.diags, mem_piList _ Λ.diags (fun i => hlsSym_mem _ (hle ⟨Λ.sizes, Λ.sum_sizes⟩ i) (Λ.diags i)), ?_⟩
    cases Λ; rfl
  · -- Sum of squares
    dsimp [L]
    rw [list_sum_flatMap]
    have hinner : ∀ sz : { sizes : Fin r → Nat // natFinSum sizes = n },
        (((piList (fun i : Fin r => lsSym (sz.val i) (hle sz i))).map
          (fun d => Multipartition.mk sz.val sz.property d)).map
          (fun Λ => (wreathIrrep irrG irrSym Λ).dim * (wreathIrrep irrG irrSym Λ).dim)).sum =
        numColorings sz.val n * natFinProd (fun i : Fin r => ((irrG i).dim * (irrG i).dim) ^ sz.val i) * natFact n := by
      intro sz
      rw [List.map_map]
      have hfn : ((fun Λ => (wreathIrrep irrG irrSym Λ).dim * (wreathIrrep irrG irrSym Λ).dim) ∘
          (fun d => Multipartition.mk sz.val sz.property d)) =
          fun d => (numColorings sz.val n * numColorings sz.val n *
            natFinProd (fun i : Fin r => ((irrG i).dim * (irrG i).dim) ^ sz.val i)) *
            natFinProd (fun i : Fin r => (irrSym (sz.val i) (d i)).dim * (irrSym (sz.val i) (d i)).dim) := by
        funext d
        dsimp [Function.comp]
        change (numColorings sz.val n * ((baseGRep irrG ⟨sz.val, sz.property, d⟩).dim * (baseSRep irrSym ⟨sz.val, sz.property, d⟩).dim)) *
          (numColorings sz.val n * ((baseGRep irrG ⟨sz.val, sz.property, d⟩).dim * (baseSRep irrSym ⟨sz.val, sz.property, d⟩).dim)) = _
        rw [baseGRep_dim, baseSRep_dim]
        have hGsq : natFinProd (fun i : Fin r => (irrG i).dim ^ sz.val i) *
            natFinProd (fun i : Fin r => (irrG i).dim ^ sz.val i) =
            natFinProd (fun i : Fin r => ((irrG i).dim * (irrG i).dim) ^ sz.val i) := by
          rw [← natFinProd_mul]
          congr 1; funext i; exact (Nat.mul_pow (irrG i).dim (irrG i).dim (sz.val i)).symm
        have hSsq : natFinProd (fun i : Fin r => (irrSym (sz.val i) (d i)).dim) *
            natFinProd (fun i : Fin r => (irrSym (sz.val i) (d i)).dim) =
            natFinProd (fun i : Fin r => (irrSym (sz.val i) (d i)).dim * (irrSym (sz.val i) (d i)).dim) :=
          (natFinProd_mul _ _).symm
        set a := numColorings sz.val n
        set b := natFinProd (fun i : Fin r => (irrG i).dim ^ sz.val i)
        set c := natFinProd (fun i : Fin r => (irrSym (sz.val i) (d i)).dim)
        calc a * (b * c) * (a * (b * c))
            = (a * a) * ((b * b) * (c * c)) := by
              rw [Nat.mul_assoc a (b * c), ← Nat.mul_assoc (b * c) a, Nat.mul_comm (b * c) a,
                  Nat.mul_assoc a (b * c), ← Nat.mul_assoc a a]
              congr 1
              rw [Nat.mul_assoc b c, ← Nat.mul_assoc c b, Nat.mul_comm c b,
                  Nat.mul_assoc b c, ← Nat.mul_assoc b b]
          _ = (a * a * (b * b)) * (c * c) := (Nat.mul_assoc _ _ _).symm
          _ = _ := by rw [hGsq, hSsq]
      rw [hfn, list_sum_map_mul_left,
          piList_sum_prod (fun i : Fin r => lsSym (sz.val i) (hle sz i))
            (fun i lam => (irrSym (sz.val i) lam).dim * (irrSym (sz.val i) lam).dim)]
      have hfact : natFinProd (fun i : Fin r => ((lsSym (sz.val i) (hle sz i)).map
          (fun lam => (irrSym (sz.val i) lam).dim * (irrSym (sz.val i) lam).dim)).sum) =
          natFinProd (fun i : Fin r => natFact (sz.val i)) := by
        congr 1; funext i; exact hlsSym_sum (sz.val i) (hle sz i)
      rw [hfact]
      set a := numColorings sz.val n
      set g := natFinProd (fun i : Fin r => ((irrG i).dim * (irrG i).dim) ^ sz.val i)
      set f := natFinProd (fun i : Fin r => natFact (sz.val i))
      calc (a * a * g) * f
          = a * g * (a * f) := by
            rw [Nat.mul_assoc (a * a) g f, Nat.mul_comm g f, ← Nat.mul_assoc (a * a) f g,
                Nat.mul_assoc a a f, Nat.mul_assoc a (a * f) g, Nat.mul_comm (a * f) g, ← Nat.mul_assoc a g (a * f)]
        _ = a * g * natFact n := by rw [numColorings_mul_fact sz.val sz.property]
    have hmap : (sizeList r n).map (fun sz =>
        (((piList (fun i : Fin r => lsSym (sz.val i) (hle sz i))).map
          (fun d => Multipartition.mk sz.val sz.property d)).map
          (fun Λ => (wreathIrrep irrG irrSym Λ).dim * (wreathIrrep irrG irrSym Λ).dim)).sum) =
        (sizeList r n).map (fun sz =>
          numColorings sz.val n * natFinProd (fun i : Fin r => ((irrG i).dim * (irrG i).dim) ^ sz.val i) * natFact n) :=
      List.map_congr_left (fun sz _ => hinner sz)
    rw [hmap, list_sum_map_mul_right, sizeList_multinomial_sum, hirrG_sum]

/-! ### Part 5b: Regular Representation & Completeness -/

/-- Left regular representation of a finite group `H` enumerated by `eH : Fin N ≃ H`. -/
private def regRep {H : Type} [Group H] {N : Nat} (eH : Fin N ≃ H) : FinRep H k where
  dim := N
  act h v t := v (eH.symm (h⁻¹ * eH t))
  act_add _ _ _ := rfl
  act_smul _ _ _ := rfl
  act_one v := by funext t; simp
  act_mul h1 h2 v := by
    funext t
    simp only [mul_inv_rev, mul_assoc, Equiv.apply_symm_apply]

/-- Evaluation intertwiner `V → regRep H` at coordinate `i : Fin V.dim`. -/
private def evalHom {H : Type} [Group H] {N : Nat} (eH : Fin N ≃ H)
    (R : FinRep H k) (i : Fin R.dim) : RepHom R (regRep eH) where
  toFun v t := R.act (eH t)⁻¹ v i
  map_add u v := by funext t; rw [R.act_add]; rfl
  map_smul c v := by funext t; rw [R.act_smul]; rfl
  map_act h v := by
    funext t
    dsimp [regRep]
    rw [Equiv.apply_symm_apply, mul_inv_rev, inv_inv, R.act_mul]

/-- Any nonzero intertwiner between two irreducible representations is an isomorphism. -/
private theorem repIso_of_nonzero_hom {H : Type} [Group H]
    (R S : FinRep H k) (hR : IsIrrep R) (hS : IsIrrep S)
    (f : RepHom R S) (v0 : Fin R.dim → k) (hne : f.toFun v0 ≠ vZero) :
    Nonempty (RepIso R S) := by
  -- Kernel is a proper invariant subspace of R, hence {0}
  have hinj : ∀ u v, f.toFun u = f.toFun v → u = v := by
    have hker : ∀ u, f.toFun u = vZero → u = vZero := by
      have hdisj := hR.2 (fun u => f.toFun u = vZero)
        (linear_map_vZero f.toFun f.map_smul)
        (fun u1 u2 h1 h2 => by rw [f.map_add, h1, h2]; funext j; dsimp [vAdd, vZero]; simp)
        (fun c u hu => by rw [f.map_smul, hu]; funext j; dsimp [vSmul, vZero]; simp)
        (fun h u hu => by rw [f.map_act, hu]; exact linear_map_vZero (S.act h) (S.act_smul h))
      rcases hdisj with h0 | hall
      · exact h0
      · exact absurd (hall v0) hne
    intro u v huv
    have hdiff : f.toFun (vAdd u (vSmul (-1 : k) v)) = vZero := by
      rw [f.map_add, f.map_smul, huv]
      funext j; dsimp [vAdd, vSmul, vZero]; simp
    have h0 := hker _ hdiff
    funext j
    have hj := congrFun h0 j
    dsimp [vAdd, vSmul, vZero] at hj
    have : u j + -(v j) = 0 := by simpa using hj
    have := congrArg (· + v j) this
    simpa [add_assoc] using this
  -- Image is a nonzero invariant subspace of S, hence univ
  have hsurj : ∀ w : Fin S.dim → k, ∃ u : Fin R.dim → k, f.toFun u = w := by
    have hdisj := hS.2 (fun w => ∃ u, f.toFun u = w)
      ⟨vZero, linear_map_vZero f.toFun f.map_smul⟩
      (fun w1 w2 ⟨u1, h1⟩ ⟨u2, h2⟩ => ⟨vAdd u1 u2, by rw [f.map_add, h1, h2]⟩)
      (fun c w ⟨u, hu⟩ => ⟨vSmul c u, by rw [f.map_smul, hu]⟩)
      (fun h w ⟨u, hu⟩ => ⟨R.act h u, by rw [f.map_act, hu]⟩)
    rcases hdisj with h0 | hall
    · exact absurd (h0 (f.toFun v0) ⟨v0, rfl⟩) hne
    · exact hall
  let invF : (Fin S.dim → k) → (Fin R.dim → k) := fun w => Classical.choose (hsurj w)
  have hright : ∀ w, f.toFun (invF w) = w := fun w => Classical.choose_spec (hsurj w)
  have hleft : ∀ u, invF (f.toFun u) = u := fun u => hinj _ _ (hright (f.toFun u))
  exact ⟨{ toFun := f.toFun, map_add := f.map_add, map_smul := f.map_smul, map_act := f.map_act,
           invFun := invF, left_inv := hleft, right_inv := hright }⟩

private theorem list_sum_eq_natFinSum {α : Type} (l : List α) (f : α → Nat) :
    (l.map f).sum = natFinSum (fun i : Fin l.length => f (l.get i)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    -- Show a + natFinSum (t.get) = natFinSum ((a :: t).get)
    have hshift : ∀ (m : Nat) (g : Fin (m + 1) → Nat),
        natFinSum g = g ⟨0, Nat.zero_lt_succ m⟩ + natFinSum (fun i : Fin m => g i.succ) := by
      intro m; induction m with
      | zero => intro g; simp [natFinSum]
      | succ m' ihm =>
        intro g
        change natFinSum (fun i : Fin (m' + 1) => g i.castSucc) + g (Fin.last (m' + 1)) =
          g ⟨0, Nat.zero_lt_succ _⟩ + (natFinSum (fun i : Fin m' => g i.castSucc.succ) + g (Fin.last m').succ)
        rw [ihm (fun i : Fin (m' + 1) => g i.castSucc), Nat.add_assoc]
        rfl
    rw [hshift t.length (fun i : Fin (a :: t).length => f ((a :: t).get i))]
    rfl

/-- Completeness: every irreducible representation of `H` is isomorphic to a unique `V Λ`. -/
private theorem completeness_of_sum_sq {H : Type} [Group H] {N : Nat} (eH : Fin N ≃ H)
    {I : Type} (L : List I) (hL_nd : L.Nodup) (hL_mem : ∀ Λ : I, Λ ∈ L)
    (V : I → FinRep H k)
    (hV_irrep : ∀ Λ, IsIrrep (V Λ))
    (hV_schur : ∀ Λ (f : RepHom (V Λ) (V Λ)), ∃ c : k, ∀ v, f.toFun v = vSmul c v)
    (hV_ne : ∀ Λ Μ, Λ ≠ Μ → ∀ (f : RepHom (V Λ) (V Μ)) v, f.toFun v = vZero)
    (hsum : (L.map (fun Λ => (V Λ).dim * (V Λ).dim)).sum = N)
    (M : FinRep H k) (hM : IsIrrep M) :
    ∃! Λ : I, Nonempty (RepIso (V Λ) M) := by
  have : DecidableEq I := Classical.decEq I
  let eL : Fin L.length ≃ I := listEquivOfNodup L hL_nd hL_mem
  let D : Fin L.length → Nat := fun a => (V (eL a)).dim * (V (eL a)).dim
  have hsumD : natFinSum D = N := by
    have h1 := list_sum_eq_natFinSum L (fun Λ => (V Λ).dim * (V Λ).dim)
    have h2 : D = fun i : Fin L.length => (V (L.get i)).dim * (V (L.get i)).dim := rfl
    rw [h2, ← h1, hsum]
  -- Extract component (a, i) of u : Fin (natFinSum D) -> k as a vector in V (eL a)
  let comp : (Fin (natFinSum D) → k) → (a : Fin L.length) → Fin (V (eL a)).dim → (Fin (V (eL a)).dim → k) :=
    fun u a i j => u ((finSumEquiv D).symm ⟨a, (finProdEquiv (V (eL a)).dim (V (eL a)).dim).symm (i, j)⟩)
  have hcomp_add : ∀ u1 u2 a i, comp (vAdd u1 u2) a i = vAdd (comp u1 a i) (comp u2 a i) := fun _ _ _ _ => rfl
  have hcomp_smul : ∀ c u a i, comp (vSmul c u) a i = vSmul c (comp u a i) := fun _ _ _ _ => rfl
  have h10 : (1 : k) ≠ 0 := fun h => by
    rcases exists_pair_ne k with ⟨x, y, hxy⟩
    exact hxy (by rw [← mul_one x, ← mul_one y, h, mul_zero, mul_zero])
  let t1 : Fin (regRep (k := k) eH).dim := eH.symm 1
  -- Assemble Φ : (Fin (natFinSum D) -> k) -> (Fin (regRep eH).dim -> k)
  let Φ : (Fin (natFinSum D) → k) → (Fin (regRep eH).dim → k) :=
    fun u => vFinSum (fun a : Fin L.length =>
      vFinSum (fun i : Fin (V (eL a)).dim => (evalHom eH (V (eL a)) i).toFun (comp u a i)))
  have hΦ_add : ∀ u1 u2, Φ (vAdd u1 u2) = vAdd (Φ u1) (Φ u2) := by
    intro u1 u2
    dsimp [Φ]
    rw [← vFinSum_add]
    congr 1; funext a
    rw [← vFinSum_add]
    congr 1; funext i
    exact (evalHom eH (V (eL a)) i).map_add (comp u1 a i) (comp u2 a i)
  have hΦ_smul : ∀ c u, Φ (vSmul c u) = vSmul c (Φ u) := by
    intro c u
    dsimp [Φ]
    rw [← vFinSum_smul]
    congr 1; funext a
    rw [← vFinSum_smul]
    congr 1; funext i
    exact (evalHom eH (V (eL a)) i).map_smul c (comp u a i)
  -- Support count: number of pairs (a, i) with comp u a i ≠ vZero
  let suppCount (u : Fin (natFinSum D) → k) : Nat :=
    natFinSum (fun a : Fin L.length =>
      natFinSum (fun i : Fin (V (eL a)).dim =>
        haveI := Classical.propDecidable (comp u a i = vZero)
        if comp u a i = vZero then 0 else 1))
  -- Injectivity of Φ by minimal support argument
  have hΦ_ker : ∀ u, Φ u = vZero → u = vZero := by
    intro u hu
    by_contra hu_ne
    have hex : ∃ m : Nat, ∃ v : Fin (natFinSum D) → k, v ≠ vZero ∧ Φ v = vZero ∧ suppCount v = m :=
      ⟨suppCount u, u, hu_ne, hu, rfl⟩
    have hmin : ∀ (P : Nat → Prop), (∃ m, P m) → ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
      intro P ⟨n0, hn0⟩
      induction n0 using Nat.strongRecOn with
      | _ n ih =>
        by_cases hlt : ∃ k, k < n ∧ P k
        · rcases hlt with ⟨k, hkn, hk⟩
          exact ih k hkn hk
        · refine ⟨n, hn0, fun k hk => ?_⟩
          by_contra hnot
          exact hlt ⟨k, Nat.lt_of_not_le hnot, hk⟩
    rcases hmin _ hex with ⟨m0, hm0_spec, hm0_min'⟩
    have hm0_min : ∀ v : Fin (natFinSum D) → k, v ≠ vZero → Φ v = vZero → m0 ≤ suppCount v :=
      fun v hv1 hv2 => hm0_min' (suppCount v) ⟨v, hv1, hv2, rfl⟩
    rcases hm0_spec with ⟨v, hv_ne, hΦv, hsupp_v⟩
    -- Find a nonzero component (a0, i0) of v
    have hex_comp : ∃ a0 : Fin L.length, ∃ i0 : Fin (V (eL a0)).dim, comp v a0 i0 ≠ vZero := by
      by_contra hall
      apply hv_ne; funext idx
      set q := finSumEquiv D idx
      set p := finProdEquiv (V (eL q.1)).dim (V (eL q.1)).dim q.2
      have h0 : comp v q.1 p.1 = vZero := by
        by_contra hne; exact hall ⟨q.1, p.1, hne⟩
      have hidx : idx = (finSumEquiv D).symm ⟨q.1, (finProdEquiv _ _).symm (p.1, p.2)⟩ := by
        have hp : (finProdEquiv (V (eL q.1)).dim (V (eL q.1)).dim).symm (p.1, p.2) = q.2 :=
          (finProdEquiv _ _).symm_apply_apply q.2
        rw [hp]; exact ((finSumEquiv D).symm_apply_apply idx).symm
      rw [hidx]; exact congrFun h0 p.2
    rcases hex_comp with ⟨a0, i0, hv_a0_ne⟩
    -- Helper: if u' has support subset of v and comp u' a0 i0 = 0 and Φ u' = 0, then u' = 0
    have hstrict : ∀ u' : Fin (natFinSum D) → k,
        (∀ a i, comp v a i = vZero → comp u' a i = vZero) →
        comp u' a0 i0 = vZero → Φ u' = vZero → u' = vZero := by
      intro u' hsub hu0 hΦu'
      by_contra hu'_ne
      have hle_supp : suppCount u' + 1 ≤ suppCount v := by
        -- Compare term by term, with strict inequality at (a0, i0)
        have hsum_le_strict : ∀ {p : Nat} (f g : Fin p → Nat) (idx0 : Fin p),
            (∀ i, f i ≤ g i) → f idx0 + 1 ≤ g idx0 → natFinSum f + 1 ≤ natFinSum g := by
          intro p; induction p with
          | zero => intro _ _ idx0; exact Fin.elim0 idx0
          | succ p' ihp =>
            intro f g idx0 hle hlt
            revert hlt
            refine Fin.lastCases ?_ ?_ idx0
            · intro hlt
              have hbase : ∀ {q : Nat} (f1 g1 : Fin q → Nat), (∀ i, f1 i ≤ g1 i) → natFinSum f1 ≤ natFinSum g1 := by
                intro q; induction q with
                | zero => intro _ _ _; exact Nat.le_refl 0
                | succ q' ihq =>
                  intro f1 g1 hle1
                  exact Nat.add_le_add (ihq _ _ (fun i => hle1 i.castSucc)) (hle1 (Fin.last q'))
              have h1 := hbase (fun i : Fin p' => f i.castSucc) (fun i : Fin p' => g i.castSucc) (fun i => hle i.castSucc)
              change natFinSum (fun i : Fin p' => f i.castSucc) + f (Fin.last p') + 1 ≤
                natFinSum (fun i : Fin p' => g i.castSucc) + g (Fin.last p')
              omega
            · intro j0 hlt
              have h1 := ihp (fun i : Fin p' => f i.castSucc) (fun i : Fin p' => g i.castSucc) j0
                (fun i => hle i.castSucc) hlt
              have h2 := hle (Fin.last p')
              change natFinSum (fun i : Fin p' => f i.castSucc) + f (Fin.last p') + 1 ≤
                natFinSum (fun i : Fin p' => g i.castSucc) + g (Fin.last p')
              omega
        refine hsum_le_strict _ _ a0 (fun a => ?_) ?_
        · have hbase : ∀ {q : Nat} (f1 g1 : Fin q → Nat), (∀ i, f1 i ≤ g1 i) → natFinSum f1 ≤ natFinSum g1 := by
            intro q; induction q with
            | zero => intro _ _ _; exact Nat.le_refl 0
            | succ q' ihq =>
              intro f1 g1 hle1
              exact Nat.add_le_add (ihq _ _ (fun i => hle1 i.castSucc)) (hle1 (Fin.last q'))
          refine hbase _ _ (fun i => ?_)
          by_cases hvi : comp v a i = vZero
          · rw [if_pos (hsub a i hvi), if_pos hvi]
          · rw [if_neg hvi]; split <;> omega
        · refine hsum_le_strict _ _ i0 (fun i => ?_) ?_
          · by_cases hvi : comp v a0 i = vZero
            · rw [if_pos (hsub a0 i hvi), if_pos hvi]
            · rw [if_neg hvi]; split <;> omega
          · rw [if_pos hu0, if_neg hv_a0_ne]
      have hge := hm0_min u' hu'_ne hΦu'
      omega
    -- Define H-action on the direct sum Fin (natFinSum D) -> k
    let actSum (h : H) (u : Fin (natFinSum D) → k) : Fin (natFinSum D) → k :=
      fun idx =>
        let q := finSumEquiv D idx
        let p := finProdEquiv (V (eL q.1)).dim (V (eL q.1)).dim q.2
        (V (eL q.1)).act h (comp u q.1 p.1) p.2
    have hcomp_actSum : ∀ h u a i, comp (actSum h u) a i = (V (eL a)).act h (comp u a i) := by
      intro h u a i; funext j; dsimp [comp, actSum]
      rw [Equiv.apply_symm_apply]; dsimp only
      rw [Equiv.apply_symm_apply]
    have hΦ_actSum : ∀ h u, Φ (actSum h u) = (regRep eH).act h (Φ u) := by
      intro h u
      dsimp [Φ]
      rw [linear_map_vFinSum ((regRep eH).act h) ((regRep eH).act_add h) ((regRep eH).act_smul h)]
      congr 1; funext a
      rw [linear_map_vFinSum ((regRep eH).act h) ((regRep eH).act_add h) ((regRep eH).act_smul h)]
      congr 1; funext i
      rw [hcomp_actSum, (evalHom eH (V (eL a)) i).map_act]
    -- Subspace P of V (eL a0): all possible (a0, i0)-components of kernel elements supported in supp(v)
    let P (w : Fin (V (eL a0)).dim → k) : Prop :=
      ∃ u' : Fin (natFinSum D) → k,
        (∀ a i, comp v a i = vZero → comp u' a i = vZero) ∧
        Φ u' = vZero ∧ comp u' a0 i0 = w
    have hP_all : ∀ w, P w := by
      have hdisj := (hV_irrep (eL a0)).2 P
        ⟨vZero, fun _ _ _ => rfl, linear_map_vZero Φ hΦ_smul, rfl⟩
        (fun w1 w2 ⟨u1, hs1, hΦ1, hc1⟩ ⟨u2, hs2, hΦ2, hc2⟩ =>
          ⟨vAdd u1 u2,
           fun a i hvi => by
             rw [hcomp_add, hs1 a i hvi, hs2 a i hvi]; funext j; dsimp [vAdd, vZero]; simp,
           by rw [hΦ_add, hΦ1, hΦ2]; funext t; dsimp [vAdd, vZero]; simp,
           by rw [hcomp_add, hc1, hc2]⟩)
        (fun c w ⟨u1, hs1, hΦ1, hc1⟩ =>
          ⟨vSmul c u1,
           fun a i hvi => by rw [hcomp_smul, hs1 a i hvi]; funext j; dsimp [vSmul, vZero]; simp,
           by rw [hΦ_smul, hΦ1]; funext t; dsimp [vSmul, vZero]; simp,
           by rw [hcomp_smul, hc1]⟩)
        (fun h w ⟨u1, hs1, hΦ1, hc1⟩ =>
          ⟨actSum h u1,
           fun a i hvi => by rw [hcomp_actSum, hs1 a i hvi]; exact linear_map_vZero _ ((V (eL a)).act_smul h),
           by rw [hΦ_actSum, hΦ1]; exact linear_map_vZero _ ((regRep eH).act_smul h),
           by rw [hcomp_actSum, hc1]⟩)
      rcases hdisj with h0 | hall
      · exact absurd (h0 (comp v a0 i0) ⟨v, fun _ _ h => h, hΦv, rfl⟩) hv_a0_ne
      · exact hall
    -- Unique lift lift(w) for every w : Fin (V (eL a0)).dim -> k
    let lift (w : Fin (V (eL a0)).dim → k) : Fin (natFinSum D) → k := Classical.choose (hP_all w)
    have hlift_sub : ∀ w a i, comp v a i = vZero → comp (lift w) a i = vZero :=
      fun w => (Classical.choose_spec (hP_all w)).1
    have hlift_Φ : ∀ w, Φ (lift w) = vZero :=
      fun w => (Classical.choose_spec (hP_all w)).2.1
    have hlift_a0 : ∀ w, comp (lift w) a0 i0 = w :=
      fun w => (Classical.choose_spec (hP_all w)).2.2
    have hlift_uniq : ∀ w (u' : Fin (natFinSum D) → k),
        (∀ a i, comp v a i = vZero → comp u' a i = vZero) →
        Φ u' = vZero → comp u' a0 i0 = w → u' = lift w := by
      intro w u' hs hΦu' hc
      have hdiff0 : vAdd u' (vSmul (-1 : k) (lift w)) = vZero := by
        refine hstrict _ (fun a i hvi => ?_) ?_ ?_
        · rw [hcomp_add, hcomp_smul, hs a i hvi, hlift_sub w a i hvi]; funext j; dsimp [vAdd, vSmul, vZero]; simp
        · rw [hcomp_add, hcomp_smul, hc, hlift_a0 w]; funext j; dsimp [vAdd, vSmul, vZero]; simp
        · rw [hΦ_add, hΦ_smul, hΦu', hlift_Φ]; funext t; dsimp [vAdd, vSmul, vZero]; simp
      funext idx
      have h0 := congrFun hdiff0 idx
      dsimp [vAdd, vSmul, vZero] at h0
      have : u' idx + -(lift w idx) = 0 := by simpa using h0
      have := congrArg (· + lift w idx) this
      simpa [add_assoc] using this
    -- Each component (a, i) of lift is an H-intertwiner V (eL a0) → V (eL a)!
    let homOf (a : Fin L.length) (i : Fin (V (eL a)).dim) : RepHom (V (eL a0)) (V (eL a)) := {
      toFun := fun w => comp (lift w) a i
      map_add := fun w1 w2 => by
        have hl : vAdd (lift w1) (lift w2) = lift (vAdd w1 w2) :=
          hlift_uniq _ _
            (fun a' i' hvi => by
              rw [hcomp_add, hlift_sub w1 a' i' hvi, hlift_sub w2 a' i' hvi]; funext j; dsimp [vAdd, vZero]; simp)
            (by rw [hΦ_add, hlift_Φ, hlift_Φ]; funext t; dsimp [vAdd, vZero]; simp)
            (by rw [hcomp_add, hlift_a0 w1, hlift_a0 w2])
        rw [← hl]; rfl
      map_smul := fun c w => by
        have hl : vSmul c (lift w) = lift (vSmul c w) :=
          hlift_uniq _ _
            (fun a' i' hvi => by rw [hcomp_smul, hlift_sub w a' i' hvi]; funext j; dsimp [vSmul, vZero]; simp)
            (by rw [hΦ_smul, hlift_Φ]; funext t; dsimp [vSmul, vZero]; simp)
            (by rw [hcomp_smul, hlift_a0 w])
        rw [← hl]; rfl
      map_act := fun h w => by
        have hl : actSum h (lift w) = lift ((V (eL a0)).act h w) :=
          hlift_uniq _ _
            (fun a' i' hvi => by rw [hcomp_actSum, hlift_sub w a' i' hvi]; exact linear_map_vZero _ ((V (eL a')).act_smul h))
            (by rw [hΦ_actSum, hlift_Φ]; exact linear_map_vZero _ ((regRep eH).act_smul h))
            (by rw [hcomp_actSum, hlift_a0])
        rw [← hl, hcomp_actSum]
    }
    -- For a ≠ a0, homOf a i = 0; for a = a0, homOf a0 i = c_i • id with c_{i0} = 1!
    let c_coeff : Fin (V (eL a0)).dim → k := fun i =>
      Classical.choose (hV_schur (eL a0) (homOf a0 i))
    have hc_spec : ∀ i w, comp (lift w) a0 i = vSmul (c_coeff i) w :=
      fun i => Classical.choose_spec (hV_schur (eL a0) (homOf a0 i))
    have hc_i0 : c_coeff i0 = 1 := by
      have h1 := congrFun (hc_spec i0 (stdBasis i0)) i0
      have h2 := congrFun (hlift_a0 (stdBasis i0)) i0
      rw [h2] at h1
      dsimp [stdBasis, vSmul] at h1
      rw [if_pos rfl, mul_one] at h1
      exact h1.symm
    -- Evaluate Φ (lift (stdBasis i0)) = vZero at t = t1 to get c_coeff i0 = 0!
    have h0_eval := congrFun (hlift_Φ (stdBasis i0)) t1
    dsimp [Φ] at h0_eval
    rw [vFinSum_apply] at h0_eval
    have houter : (fun a : Fin L.length =>
        vFinSum (fun i : Fin (V (eL a)).dim => (evalHom eH (V (eL a)) i).toFun (comp (lift (stdBasis i0)) a i)) t1) =
        fun a => if a = a0 then c_coeff i0 else 0 := by
      funext a
      rw [vFinSum_apply]
      by_cases ha : a = a0
      · subst ha
        rw [if_pos rfl]
        have hinner : (fun i : Fin (V (eL a)).dim =>
            (evalHom eH (V (eL a)) i).toFun (comp (lift (stdBasis i0)) a i) t1) =
            fun i => if i = i0 then c_coeff i else 0 := by
          funext i
          dsimp [evalHom, t1]
          rw [Equiv.apply_symm_apply, inv_one, (V (eL a)).act_one, hc_spec i (stdBasis i0)]
          dsimp [vSmul, stdBasis]
          by_cases hi : i = i0
          · subst hi; simp
          · simp [hi]
        rw [hinner, kFinSum_ite_eq]
      · rw [if_neg ha]
        have hne_I : eL a0 ≠ eL a := fun heq => ha (eL.injective heq).symm
        have hinner : (fun i : Fin (V (eL a)).dim =>
            (evalHom eH (V (eL a)) i).toFun (comp (lift (stdBasis i0)) a i) t1) =
            fun _ => 0 := by
          funext i
          have h0 : comp (lift (stdBasis i0)) a i = vZero :=
            hV_ne (eL a0) (eL a) hne_I (homOf a i) (stdBasis i0)
          rw [h0]
          exact congrFun (linear_map_vZero (evalHom eH (V (eL a)) i).toFun (evalHom eH (V (eL a)) i).map_smul) _
        rw [hinner]; exact kFinSum_zero
    rw [houter, kFinSum_ite_eq, hc_i0] at h0_eval
    exact h10 h0_eval
  -- Hence Φ is injective, and since natFinSum D = N, Φ is surjective!
  have hΦ_inj : ∀ u1 u2, Φ u1 = Φ u2 → u1 = u2 := by
    intro u1 u2 hEq
    have hdiff : Φ (vAdd u1 (vSmul (-1 : k) u2)) = vZero := by
      rw [hΦ_add, hΦ_smul, hEq]; funext t; dsimp [vAdd, vSmul, vZero]; simp
    have h0 := hΦ_ker _ hdiff
    funext idx
    have hi := congrFun h0 idx
    dsimp [vAdd, vSmul, vZero] at hi
    have : u1 idx + -(u2 idx) = 0 := by simpa using hi
    have := congrArg (· + u2 idx) this
    simpa [add_assoc] using this
  have hsumD' : natFinSum D = (regRep (k := k) eH).dim := hsumD
  have hΦ_surj : ∀ y : Fin (regRep eH).dim → k, ∃ u : Fin (natFinSum D) → k, Φ u = y := by
    let Φ' : (Fin (regRep eH).dim → k) → (Fin (regRep eH).dim → k) := fun x => Φ (fun idx => x (Fin.cast hsumD' idx))
    have hΦ'_surj := linear_surjective_of_injective Φ'
      (fun u1 u2 => hΦ_add (fun idx => u1 (Fin.cast hsumD' idx)) (fun idx => u2 (Fin.cast hsumD' idx)))
      (fun c u => hΦ_smul c (fun idx => u (Fin.cast hsumD' idx)))
      (fun u1 u2 hEq => by
        have h0 := hΦ_inj (fun idx => u1 (Fin.cast hsumD' idx)) (fun idx => u2 (Fin.cast hsumD' idx)) hEq
        funext i
        have hi := congrFun h0 (Fin.cast hsumD'.symm i)
        simpa using hi)
    intro y
    rcases hΦ'_surj y with ⟨x, hx⟩
    exact ⟨fun idx => x (Fin.cast hsumD' idx), hx⟩
  -- Construct nonzero intertwiner ψ : regRep eH → M
  let m0 : Fin M.dim → k := stdBasis ⟨0, hM.1⟩
  let ψ : RepHom (regRep eH) M := {
    toFun := fun w => vFinSum (fun t : Fin N => vSmul (w t) (M.act (eH t) m0))
    map_add := fun w1 w2 => by
      rw [← vFinSum_add]; congr 1; funext t; funext j; dsimp [vAdd, vSmul]; rw [add_mul]
    map_smul := fun c w => by
      rw [← vFinSum_smul]; congr 1; funext t; funext j; dsimp [vSmul]; rw [mul_assoc]
    map_act := fun h w => by
      rw [linear_map_vFinSum (M.act h) (M.act_add h) (M.act_smul h)]
      let π : Equiv.Perm (Fin N) :=
        { toFun := fun t => eH.symm (h * eH t)
          invFun := fun t => eH.symm (h⁻¹ * eH t)
          left_inv := fun t => by simp [← mul_assoc]
          right_inv := fun t => by simp [← mul_assoc] }
      have hperm := vFinSum_perm π (fun t : Fin N => vSmul ((regRep eH).act h w t) (M.act (eH t) m0))
      rw [← hperm]
      congr 1; funext t
      dsimp [π, regRep]
      rw [Equiv.apply_symm_apply, ← mul_assoc, inv_mul_cancel, one_mul, Equiv.symm_apply_apply,
          M.act_smul, M.act_mul]
  }
  have hψ_one : ψ.toFun (stdBasis t1) = m0 := by
    dsimp [ψ]
    funext j; rw [vFinSum_apply]
    have hfn : (fun t : Fin N => vSmul (stdBasis t1 t) (M.act (eH t) m0) j) =
        fun t => if t = eH.symm 1 then m0 j else 0 := by
      funext t; dsimp [stdBasis, vSmul, t1]
      by_cases ht : t = eH.symm 1
      · subst ht; simp [Equiv.apply_symm_apply, M.act_one]; intro h; exact absurd rfl h
      · simp [ht]; intro h; exact absurd h ht
    rw [hfn, kFinSum_ite_eq]
  have hm0_ne : m0 ≠ vZero := by
    intro h0
    have := congrFun h0 ⟨0, hM.1⟩
    dsimp [m0, stdBasis, vZero] at this
    exact h10 (by simpa using this)
  -- Lift stdBasis t1 through Φ to find a nonzero RepHom (V (eL a)) M
  rcases hΦ_surj (stdBasis t1) with ⟨u, hu⟩
  have hψΦ_ne : ψ.toFun (Φ u) ≠ vZero := by rw [hu, hψ_one]; exact hm0_ne
  have hex_hom : ∃ a : Fin L.length, ∃ i : Fin (V (eL a)).dim,
      ψ.toFun ((evalHom eH (V (eL a)) i).toFun (comp u a i)) ≠ vZero := by
    by_contra hall
    apply hψΦ_ne
    dsimp [Φ]
    rw [linear_map_vFinSum ψ.toFun ψ.map_add ψ.map_smul]
    funext j; rw [vFinSum_apply]
    have h0 : (fun a : Fin L.length =>
        ψ.toFun (vFinSum (fun i : Fin (V (eL a)).dim => (evalHom eH (V (eL a)) i).toFun (comp u a i))) j) =
        fun _ => 0 := by
      funext a
      rw [linear_map_vFinSum ψ.toFun ψ.map_add ψ.map_smul, vFinSum_apply]
      have h0i : (fun i : Fin (V (eL a)).dim =>
          ψ.toFun ((evalHom eH (V (eL a)) i).toFun (comp u a i)) j) = fun _ => 0 := by
        funext i
        have hi : ψ.toFun ((evalHom eH (V (eL a)) i).toFun (comp u a i)) = vZero := by
          by_contra hne; exact hall ⟨a, i, hne⟩
        exact congrFun hi j
      rw [h0i]; exact kFinSum_zero
    rw [h0]; exact kFinSum_zero
  rcases hex_hom with ⟨a, i, hne⟩
  let f : RepHom (V (eL a)) M := {
    toFun := fun w => ψ.toFun ((evalHom eH (V (eL a)) i).toFun w)
    map_add := fun w1 w2 => by rw [(evalHom eH (V (eL a)) i).map_add, ψ.map_add]
    map_smul := fun c w => by rw [(evalHom eH (V (eL a)) i).map_smul, ψ.map_smul]
    map_act := fun h w => by rw [(evalHom eH (V (eL a)) i).map_act, ψ.map_act]
  }
  have hiso : Nonempty (RepIso (V (eL a)) M) :=
    repIso_of_nonzero_hom (V (eL a)) M (hV_irrep (eL a)) hM f (comp u a i) hne
  refine ⟨eL a, hiso, fun Λ ⟨isoΛ⟩ => ?_⟩
  by_contra hne_Λ
  rcases hiso with ⟨isoA⟩
  let compHom : RepHom (V Λ) (V (eL a)) := {
    toFun := fun w => isoA.invFun (isoΛ.toFun w)
    map_add := fun w1 w2 => by
      have h : isoA.toFun (isoA.invFun (isoΛ.toFun (vAdd w1 w2))) =
          isoA.toFun (vAdd (isoA.invFun (isoΛ.toFun w1)) (isoA.invFun (isoΛ.toFun w2))) := by
        rw [isoA.right_inv, isoΛ.map_add, isoA.map_add, isoA.right_inv, isoA.right_inv]
      have := congrArg isoA.invFun h
      rwa [isoA.left_inv, isoA.left_inv] at this
    map_smul := fun c w => by
      have h : isoA.toFun (isoA.invFun (isoΛ.toFun (vSmul c w))) =
          isoA.toFun (vSmul c (isoA.invFun (isoΛ.toFun w))) := by
        rw [isoA.right_inv, isoΛ.map_smul, isoA.map_smul, isoA.right_inv]
      have := congrArg isoA.invFun h
      rwa [isoA.left_inv, isoA.left_inv] at this
    map_act := fun h w => by
      have h1 : isoA.toFun (isoA.invFun (isoΛ.toFun ((V Λ).act h w))) =
          isoA.toFun ((V (eL a)).act h (isoA.invFun (isoΛ.toFun w))) := by
        rw [isoA.right_inv, isoΛ.map_act, isoA.map_act, isoA.right_inv]
      have := congrArg isoA.invFun h1
      rwa [isoA.left_inv, isoA.left_inv] at this
  }
  have h0 := hV_ne Λ (eL a) hne_Λ compHom (stdBasis ⟨0, (hV_irrep Λ).1⟩)
  have h1 : isoΛ.toFun (stdBasis ⟨0, (hV_irrep Λ).1⟩) = vZero := by
    have := congrArg isoA.toFun h0
    dsimp [compHom] at this
    rw [isoA.right_inv, linear_map_vZero isoA.toFun isoA.map_smul] at this
    exact this
  have h2 : stdBasis ⟨0, (hV_irrep Λ).1⟩ = (vZero : Fin (V Λ).dim → k) := by
    have := congrArg isoΛ.invFun h1
    rw [isoΛ.left_inv] at this
    have hinv0 : isoΛ.invFun vZero = vZero := by
      have h3 := congrArg isoΛ.invFun (linear_map_vZero isoΛ.toFun isoΛ.map_smul)
      rw [isoΛ.left_inv] at h3
      exact h3.symm
    exact this.trans hinv0
  have h3 := congrFun h2 ⟨0, (hV_irrep Λ).1⟩
  dsimp [stdBasis, vZero] at h3
  exact h10 (by simpa using h3)

private theorem main_proof :
    ∀ (G : Type) [Group G] (ordG : Nat) (enumG : Fin ordG → G),
      (∀ i j, enumG i = enumG j → i = j) →
      (∀ g : G, ∃ i, enumG i = g) →
      ∀ (n : Nat) (k : Type) [Field k],
        (∀ m : Nat, (m : k) = 0 → m = 0) →
        ∀ (r : Nat) (irrG : Fin r → FinRep G k),
          IsCompleteIrrG G ordG k r irrG →
          ∀ (irrSym : ∀ (m : Nat), Partition m → FinRep (Equiv.Perm (Fin m)) k),
            IsCompleteIrrSym n k irrSym →
            ∃ V : Multipartition r n → FinRep (WreathProd G n) k,
              (∀ Λ : Multipartition r n,
                (V Λ).dim * natFinProd (fun i => natFact (Λ.sizes i)) =
                  natFact n * natFinProd (fun i =>
                    (irrG i).dim ^ (Λ.sizes i) *
                      (irrSym (Λ.sizes i) (Λ.diags i)).dim)) ∧
              (∀ Λ : Multipartition r n, IsIrrep (V Λ)) ∧
              (∀ Λ : Multipartition r n, ∀ (f : RepHom (V Λ) (V Λ)),
                ∃ c : k, ∀ v, f.toFun v = vSmul c v) ∧
              (∀ Λ Μ : Multipartition r n, Λ ≠ Μ →
                ∀ (f : RepHom (V Λ) (V Μ)) v, f.toFun v = vZero) ∧
              (∃ L : List (Multipartition r n),
                L.Nodup ∧ (∀ Λ : Multipartition r n, Λ ∈ L) ∧
                (L.map (fun Λ => (V Λ).dim * (V Λ).dim)).sum = ordG ^ n * natFact n) ∧
              (∀ M : FinRep (WreathProd G n) k, IsIrrep M →
                ∃! Λ : Multipartition r n, Nonempty (RepIso (V Λ) M)) := by
  intro G _ ordG enumG hinj hsurj n k _ hchar r irrG hIrrG irrSym hIrrSym
  let eG : Fin ordG ≃ G := Equiv.ofBijective enumG ⟨hinj, hsurj⟩
  rcases hIrrG with ⟨hirrG_irr, hirrG_schur, hirrG_ne, hirrG_sum⟩
  rcases hIrrSym with ⟨hirrSym_irr, hirrSym_schur, hirrSym_ne, hirrSym_list⟩
  have hirrG_dim : ∀ i, 0 < (irrG i).dim := fun i => (hirrG_irr i).1
  have hirrSym_dim : ∀ m, m ≤ n → ∀ lam, 0 < (irrSym m lam).dim := fun m hm lam => (hirrSym_irr m hm lam).1
  refine ⟨wreathIrrep irrG irrSym, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun Λ => wreathIrrep_dim irrG irrSym Λ
  · exact fun Λ => wreathIrrep_isIrrep eG hchar irrG hirrG_ne hirrG_dim hirrG_schur
      irrSym hirrSym_dim hirrSym_schur Λ
  · exact fun Λ F => wreathIrrep_hom_scalar irrG hirrG_ne hirrG_dim hirrG_schur
      irrSym hirrSym_dim hirrSym_schur Λ F
  · exact fun Λ Μ hne F v => wreathIrrep_hom_zero irrG hirrG_ne hirrG_dim hirrG_schur
      irrSym hirrSym_ne Λ Μ hne F v
  · exact wreathIrrep_complete_list irrG hirrG_sum irrSym hirrSym_list
  · intro M hM
    rcases wreathIrrep_complete_list irrG hirrG_sum irrSym hirrSym_list with ⟨L, hL_nd, hL_mem, hL_sum⟩
    exact completeness_of_sum_sq (wreathEnum eG n) L hL_nd hL_mem (wreathIrrep irrG irrSym)
      (fun Λ => wreathIrrep_isIrrep eG hchar irrG hirrG_ne hirrG_dim hirrG_schur
        irrSym hirrSym_dim hirrSym_schur Λ)
      (fun Λ F => wreathIrrep_hom_scalar irrG hirrG_ne hirrG_dim hirrG_schur
        irrSym hirrSym_dim hirrSym_schur Λ F)
      (fun Λ Μ hne F v => wreathIrrep_hom_zero irrG hirrG_ne hirrG_dim hirrG_schur
        irrSym hirrSym_ne Λ Μ hne F v)
      hL_sum M hM

end CompletenessAndMain

end OMA.P_mo_138054

theorem OMA.solution : type_of% @OMA.S_mo_138054.main :=
  OMA.P_mo_138054.main_proof

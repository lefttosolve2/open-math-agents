import OMAStatements.S_mo_72815

/-!
# Proof of MathOverflow 72815: Equivalence Between Parabolic and Orbifold Bundles

Purely constructive proof (`[propext, Quot.sound]`, zero extra imports) establishing the
Biswas–Borne equivalence of categories `Par_N(R, t) ≃ Orb_N(R, t)` over a local `N`-th
root cover `Spec(R[u]/(u^N - t)) / μ_N`, together with the explicit pullback formula and
weight-`k/N` orbifold twists.
-/

namespace OMA.P_mo_72815

open OMA.S_mo_72815

/-! ### 1. Transport Helpers, Cyclic Indexing on `Fin N`, and Module Helpers -/

private theorem cast_zero {R : CommRingData} {M₁ M₂ : RMod R} (e : M₁ = M₂) :
    (congrArg RMod.Carrier e) ▸ M₁.zero = M₂.zero := by
  cases e; rfl

private theorem cast_add {R : CommRingData} {M₁ M₂ : RMod R} (e : M₁ = M₂) (a b : M₁.Carrier) :
    (congrArg RMod.Carrier e) ▸ M₁.add a b =
    M₂.add ((congrArg RMod.Carrier e) ▸ a) ((congrArg RMod.Carrier e) ▸ b) := by
  cases e; rfl

private theorem cast_smul {R : CommRingData} {M₁ M₂ : RMod R} (e : M₁ = M₂) (r : R.Carrier)
    (a : M₁.Carrier) :
    (congrArg RMod.Carrier e) ▸ M₁.smul r a =
    M₂.smul r ((congrArg RMod.Carrier e) ▸ a) := by
  cases e; rfl

private theorem cast_hom {R : CommRingData} {α : Type} {P Q : α → RMod R}
    (f : ∀ i, RModHom R (P i) (Q i)) {i j : α} (e : i = j) (x : (P i).Carrier) :
    (f j).toFun ((congrArg RMod.Carrier (congrArg P e)) ▸ x) =
    (congrArg RMod.Carrier (congrArg Q e)) ▸ (f i).toFun x := by
  cases e; rfl

private theorem cast_eval {α : Type} {F : α → Type} (s : ∀ i, F i) {i j : α} (e : i = j) :
    (congrArg F e) ▸ s i = s j := by
  cases e; rfl

private theorem cast_eval_direct {α : Type} {F : α → Type} (s : ∀ i, F i) {i j : α} (e : i = j) :
    e ▸ s i = s j := by
  cases e; rfl

private theorem cast_const_direct {α β : Type} {i j : α} (e : i = j) (x : β) :
    Eq.rec (motive := fun _ _ => β) x e = x := by
  cases e; rfl

private theorem cast_trans_apply {R : CommRingData} {N : Nat} (hN : 0 < N)
    (E : Fin N → RMod R)
    (trans : ∀ i : Fin N, RModHom R (E i) (E (cycNext hN i)))
    (s : ∀ i : Fin N, (E i).Carrier) {a b : Fin N} (e : a = b)
    (e' : cycNext hN a = cycNext hN b) :
    (congrArg RMod.Carrier (congrArg E e')) ▸ (trans a).toFun (s a) =
    (trans b).toFun (s b) := by
  cases e; rfl

private theorem rmodHom_ext {R : CommRingData} {M N : RMod R} {f g : RModHom R M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  congr 1
  funext x
  exact h x

private def cycPrev {N : Nat} (hN : 0 < N) (i : Fin N) : Fin N :=
  ⟨(i.val + N - 1) % N, Nat.mod_lt _ hN⟩

private theorem cycNext_cycPrev {N : Nat} (hN : 0 < N) (i : Fin N) :
    cycNext hN (cycPrev hN i) = i := by
  apply Fin.ext
  change (((i.val + N - 1) % N + 1) % N) = i.val
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0]
    have h1 : (0 + N - 1) % N = 0 + N - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : 0 + N - 1 + 1 = N := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (i.val + N - 1) % N = i.val - 1 := by
      have ha : i.val + N - 1 = (i.val - 1) + N := by omega
      rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

private theorem cycPrev_cycNext {N : Nat} (hN : 0 < N) (i : Fin N) :
    cycPrev hN (cycNext hN i) = i := by
  apply Fin.ext
  change (((i.val + 1) % N + N - 1) % N) = i.val
  have hi := i.isLt
  by_cases hlast : i.val + 1 = N
  · rw [hlast, Nat.mod_self]
    have h1 : 0 + N - 1 = i.val := by omega
    rw [h1, Nat.mod_eq_of_lt hi]
  · have hmod : (i.val + 1) % N = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have h1 : i.val + 1 + N - 1 = i.val + N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private theorem cycShift_val {N : Nat} (hN : 0 < N) :
    ∀ (k : Nat) (i : Fin N), (cycShift hN k i).val = (i.val + k) % N
  | 0, i => by
      change i.val = (i.val + 0) % N
      rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
  | k + 1, i => by
      change ((cycShift hN k i).val + 1) % N = (i.val + (k + 1)) % N
      rw [cycShift_val hN k i, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private theorem cycShift_N {N : Nat} (hN : 0 < N) (i : Fin N) :
    cycShift hN N i = i := by
  apply Fin.ext
  rw [cycShift_val hN N i, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private theorem rmod_add_zero {R : CommRingData} (M : RMod R) (x : M.Carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem embed_same {R : CommRingData} {N : Nat} (E : Fin N → RMod R)
    (i : Fin N) (x : (E i).Carrier) : embed E i x i = x := by
  simp only [embed, ↓reduceDIte]

private theorem embed_ne {R : CommRingData} {N : Nat} (E : Fin N → RMod R)
    {i j : Fin N} (h : i ≠ j) (x : (E i).Carrier) : embed E i x j = (E j).zero := by
  simp only [embed, dif_neg h]

private theorem embed_zero {R : CommRingData} {N : Nat} (E : Fin N → RMod R) (i : Fin N) :
    embed E i (E i).zero = (directSum E).zero := by
  funext j
  by_cases h : i = j
  · subst h; exact embed_same E i (E i).zero
  · exact embed_ne E h (E i).zero

private theorem embed_add {R : CommRingData} {N : Nat} (E : Fin N → RMod R)
    (i : Fin N) (x y : (E i).Carrier) :
    embed E i ((E i).add x y) = (directSum E).add (embed E i x) (embed E i y) := by
  funext j
  by_cases h : i = j
  · subst h
    change embed E i ((E i).add x y) i = (E i).add (embed E i x i) (embed E i y i)
    rw [embed_same, embed_same, embed_same]
  · change embed E i ((E i).add x y) j = (E j).add (embed E i x j) (embed E i y j)
    rw [embed_ne E h, embed_ne E h, embed_ne E h, (E j).zero_add]

private theorem embed_smul {R : CommRingData} {N : Nat} (E : Fin N → RMod R)
    (i : Fin N) (r : R.Carrier) (x : (E i).Carrier) :
    embed E i ((E i).smul r x) = (directSum E).smul r (embed E i x) := by
  funext j
  by_cases h : i = j
  · subst h
    change embed E i ((E i).smul r x) i = (E i).smul r (embed E i x i)
    rw [embed_same, embed_same]
  · change embed E i ((E i).smul r x) j = (E j).smul r (embed E i x j)
    rw [embed_ne E h, embed_ne E h, (E j).smul_zero]

/-! ### 2. Finite Sum Decomposition in `directSum E` and Degree-`+1` Operator Structure -/

private def prefixSum {R : CommRingData} {N : Nat} (E : Fin N → RMod R)
    (s : (directSum E).Carrier) : (m : Nat) → m ≤ N → (directSum E).Carrier
  | 0, _ => (directSum E).zero
  | m + 1, hm =>
      (directSum E).add (prefixSum E s m (by omega)) (embed E ⟨m, hm⟩ (s ⟨m, hm⟩))

private theorem prefixSum_eval {R : CommRingData} {N : Nat} (E : Fin N → RMod R)
    (s : (directSum E).Carrier) :
    ∀ (m : Nat) (hm : m ≤ N) (j : Fin N),
      prefixSum E s m hm j = if j.val < m then s j else (E j).zero
  | 0, _, j => rfl
  | m + 1, hm, j => by
      change (E j).add (prefixSum E s m (by omega) j) (embed E ⟨m, hm⟩ (s ⟨m, hm⟩) j) =
        if j.val < m + 1 then s j else (E j).zero
      rw [prefixSum_eval E s m (by omega) j]
      by_cases hlt : j.val < m
      · have hne : (⟨m, hm⟩ : Fin N) ≠ j := fun h => by
          have hv : m = j.val := congrArg Fin.val h; omega
        rw [if_pos hlt, embed_ne E hne, rmod_add_zero, if_pos (by omega)]
      · by_cases heq : j.val = m
        · have hj : (⟨m, hm⟩ : Fin N) = j := Fin.ext heq.symm
          rw [if_neg hlt, (E j).zero_add, if_pos (by omega)]
          subst hj
          exact embed_same E _ _
        · have hne : (⟨m, hm⟩ : Fin N) ≠ j := fun h => by
            have hv : m = j.val := congrArg Fin.val h; omega
          rw [if_neg hlt, embed_ne E hne, (E j).zero_add, if_neg (by omega)]

private theorem prefixSum_N {R : CommRingData} {N : Nat} (E : Fin N → RMod R)
    (s : (directSum E).Carrier) :
    prefixSum E s N (Nat.le_refl N) = s := by
  funext j
  rw [prefixSum_eval E s N (Nat.le_refl N) j, if_pos j.isLt]

private theorem uOp_prefixSum {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    (A : OrbObj R t hN) (s : (directSum A.piece).Carrier) :
    ∀ (m : Nat) (hm : m ≤ N) (j : Fin N),
      A.uOp.toFun (prefixSum A.piece s m hm) j =
      if (cycPrev hN j).val < m then
        A.uOp.toFun (embed A.piece (cycPrev hN j) (s (cycPrev hN j))) j
      else (A.piece j).zero
  | 0, _, j => by
      change A.uOp.toFun (directSum A.piece).zero j = (A.piece j).zero
      rw [A.uOp.map_zero]
      rfl
  | m + 1, hm, j => by
      change A.uOp.toFun ((directSum A.piece).add (prefixSum A.piece s m (by omega))
        (embed A.piece ⟨m, hm⟩ (s ⟨m, hm⟩))) j = _
      rw [A.uOp.map_add]
      change (A.piece j).add (A.uOp.toFun (prefixSum A.piece s m (by omega)) j)
        (A.uOp.toFun (embed A.piece ⟨m, hm⟩ (s ⟨m, hm⟩)) j) = _
      rw [uOp_prefixSum A s m (by omega) j]
      by_cases hlt : (cycPrev hN j).val < m
      · have hne_prev : (⟨m, hm⟩ : Fin N) ≠ cycPrev hN j := fun h => by
          have hv : m = (cycPrev hN j).val := congrArg Fin.val h; omega
        have hne_j : j ≠ cycNext hN ⟨m, hm⟩ := fun h => by
          apply hne_prev
          have h1 := congrArg (cycPrev hN) h
          rw [cycPrev_cycNext] at h1
          exact h1.symm
        rw [if_pos hlt, A.uOp_deg1 _ _ _ hne_j, rmod_add_zero, if_pos (by omega)]
      · by_cases heq : (cycPrev hN j).val = m
        · have hm_eq : (⟨m, hm⟩ : Fin N) = cycPrev hN j := Fin.ext heq.symm
          rw [if_neg hlt, (A.piece j).zero_add, if_pos (by omega), hm_eq]
        · have hne_prev : (⟨m, hm⟩ : Fin N) ≠ cycPrev hN j := fun h => by
            have hv : m = (cycPrev hN j).val := congrArg Fin.val h; omega
          have hne_j : j ≠ cycNext hN ⟨m, hm⟩ := fun h => by
            apply hne_prev
            have h1 := congrArg (cycPrev hN) h
            rw [cycPrev_cycNext] at h1
            exact h1.symm
          rw [if_neg hlt, A.uOp_deg1 _ _ _ hne_j, (A.piece j).zero_add, if_neg (by omega)]

private theorem uOp_eq_parShift {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    (A : OrbObj R t hN) (s : (directSum A.piece).Carrier) (j : Fin N) :
    A.uOp.toFun s j = A.uOp.toFun (embed A.piece (cycPrev hN j) (s (cycPrev hN j))) j := by
  have h := uOp_prefixSum A s N (Nat.le_refl N) j
  rw [prefixSum_N, if_pos (cycPrev hN j).isLt] at h
  exact h

/-! ### 3. Mutually Inverse Functors `Par_N(R, t) ⇄ Orb_N(R, t)` -/

private def parShiftOp {R : CommRingData} {N : Nat} (hN : 0 < N)
    (E : Fin N → RMod R)
    (trans : ∀ i : Fin N, RModHom R (E i) (E (cycNext hN i))) :
    RModHom R (directSum E) (directSum E) where
  toFun s j :=
    (congrArg RMod.Carrier (congrArg E (cycNext_cycPrev hN j))) ▸
      (trans (cycPrev hN j)).toFun (s (cycPrev hN j))
  map_zero := by
    funext j
    change (congrArg RMod.Carrier (congrArg E (cycNext_cycPrev hN j))) ▸
      (trans (cycPrev hN j)).toFun (E (cycPrev hN j)).zero = (E j).zero
    rw [(trans (cycPrev hN j)).map_zero, cast_zero (congrArg E (cycNext_cycPrev hN j))]
  map_add s₁ s₂ := by
    funext j
    change (congrArg RMod.Carrier (congrArg E (cycNext_cycPrev hN j))) ▸
      (trans (cycPrev hN j)).toFun ((E (cycPrev hN j)).add (s₁ (cycPrev hN j)) (s₂ (cycPrev hN j))) = _
    rw [(trans (cycPrev hN j)).map_add, cast_add (congrArg E (cycNext_cycPrev hN j))]
    rfl
  map_smul r s := by
    funext j
    change (congrArg RMod.Carrier (congrArg E (cycNext_cycPrev hN j))) ▸
      (trans (cycPrev hN j)).toFun ((E (cycPrev hN j)).smul r (s (cycPrev hN j))) = _
    rw [(trans (cycPrev hN j)).map_smul, cast_smul (congrArg E (cycNext_cycPrev hN j))]
    rfl

private theorem parShiftOp_at_cycNext {R : CommRingData} {N : Nat} (hN : 0 < N)
    (E : Fin N → RMod R)
    (trans : ∀ i : Fin N, RModHom R (E i) (E (cycNext hN i)))
    (s : (directSum E).Carrier) (i : Fin N) :
    (parShiftOp hN E trans).toFun s (cycNext hN i) = (trans i).toFun (s i) :=
  cast_trans_apply hN E trans s (cycPrev_cycNext hN i) (cycNext_cycPrev hN (cycNext hN i))

private theorem iterFun_parShift_eval {R : CommRingData} {N : Nat} (hN : 0 < N)
    (E : Fin N → RMod R)
    (trans : ∀ i : Fin N, RModHom R (E i) (E (cycNext hN i)))
    (s : (directSum E).Carrier) :
    ∀ (k : Nat) (i : Fin N),
      iterFun (parShiftOp hN E trans).toFun k s (cycShift hN k i) =
      parIter hN E trans k i (s i)
  | 0, _ => rfl
  | k + 1, i => by
      change (parShiftOp hN E trans).toFun (iterFun (parShiftOp hN E trans).toFun k s)
        (cycNext hN (cycShift hN k i)) =
        (trans (cycShift hN k i)).toFun (parIter hN E trans k i (s i))
      rw [parShiftOp_at_cycNext, iterFun_parShift_eval hN E trans s k i]

private def parToOrbObj {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    (P : ParObj R t hN) : OrbObj R t hN where
  piece := P.piece
  uOp := parShiftOp hN P.piece P.trans
  uOp_deg1 i x j hne := by
    have hne_prev : i ≠ cycPrev hN j := fun h => by
      apply hne
      have h1 := congrArg (cycNext hN) h
      rw [cycNext_cycPrev] at h1
      exact h1.symm
    change (congrArg RMod.Carrier (congrArg P.piece (cycNext_cycPrev hN j))) ▸
      (P.trans (cycPrev hN j)).toFun (embed P.piece i x (cycPrev hN j)) = (P.piece j).zero
    rw [embed_ne P.piece hne_prev, (P.trans (cycPrev hN j)).map_zero,
        cast_zero (congrArg P.piece (cycNext_cycPrev hN j))]
  uOp_pow_N s := by
    funext i
    have h1 := iterFun_parShift_eval hN P.piece P.trans s N i
    have h2 := P.cycle_eq_t i (s i) (cycShift_N hN i)
    have h3 : (cycShift_N hN i) ▸
        iterFun (parShiftOp hN P.piece P.trans).toFun N s (cycShift hN N i) =
        iterFun (parShiftOp hN P.piece P.trans).toFun N s i :=
      cast_eval_direct (iterFun (parShiftOp hN P.piece P.trans).toFun N s) (cycShift_N hN i)
    rw [← h3, h1]
    exact h2

private def orbTrans {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    (A : OrbObj R t hN) (i : Fin N) :
    RModHom R (A.piece i) (A.piece (cycNext hN i)) where
  toFun x := A.uOp.toFun (embed A.piece i x) (cycNext hN i)
  map_zero := by
    rw [embed_zero, A.uOp.map_zero]; rfl
  map_add x y := by
    rw [embed_add, A.uOp.map_add]; rfl
  map_smul r x := by
    rw [embed_smul, A.uOp.map_smul]; rfl

private theorem orb_uOp_eq_parShiftOp {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    (A : OrbObj R t hN) :
    A.uOp = parShiftOp hN A.piece (orbTrans A) := by
  apply rmodHom_ext
  intro s
  funext j
  rw [uOp_eq_parShift A s j]
  exact (cast_eval (A.uOp.toFun (embed A.piece (cycPrev hN j) (s (cycPrev hN j))))
    (cycNext_cycPrev hN j)).symm

private def orbToParObj {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    (A : OrbObj R t hN) : ParObj R t hN where
  piece := A.piece
  trans := orbTrans A
  cycle_eq_t i x h := by
    have hop := orb_uOp_eq_parShiftOp A
    have h1 := iterFun_parShift_eval hN A.piece (orbTrans A) (embed A.piece i x) N i
    have h2 : iterFun A.uOp.toFun N (embed A.piece i x) (cycShift hN N i) =
        parIter hN A.piece (orbTrans A) N i (embed A.piece i x i) := by
      rw [hop]; exact h1
    rw [embed_same] at h2
    have h3 : h ▸ iterFun A.uOp.toFun N (embed A.piece i x) (cycShift hN N i) =
        iterFun A.uOp.toFun N (embed A.piece i x) i :=
      cast_eval_direct (iterFun A.uOp.toFun N (embed A.piece i x)) h
    rw [← h2, h3, A.uOp_pow_N]
    dsimp only
    rw [embed_same]

private theorem orbToPar_parToOrb {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    (P : ParObj R t hN) : orbToParObj (parToOrbObj P) = P := by
  cases P with
  | mk piece trans cycle_eq_t =>
    simp only [orbToParObj, parToOrbObj]
    congr 1
    funext i
    apply rmodHom_ext
    intro x
    change (parShiftOp hN piece trans).toFun (embed piece i x) (cycNext hN i) = (trans i).toFun x
    rw [parShiftOp_at_cycNext, embed_same]

private theorem parToOrb_orbToPar {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    (A : OrbObj R t hN) : parToOrbObj (orbToParObj A) = A := by
  have hop := orb_uOp_eq_parShiftOp A
  cases A with
  | mk piece uOp uOp_deg1 uOp_pow_N =>
    simp only [parToOrbObj, orbToParObj]
    congr 1
    exact hop.symm

private def parToOrbHom {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    {P Q : ParObj R t hN} (f : ParHom P Q) : OrbHom (parToOrbObj P) (parToOrbObj Q) where
  comp := f.comp
  comm_u (s : ∀ i, (P.piece i).Carrier) j := by
    change (f.comp j).toFun ((congrArg RMod.Carrier (congrArg P.piece (cycNext_cycPrev hN j))) ▸
      (P.trans (cycPrev hN j)).toFun (s (cycPrev hN j))) =
      (congrArg RMod.Carrier (congrArg Q.piece (cycNext_cycPrev hN j))) ▸
      (Q.trans (cycPrev hN j)).toFun ((f.comp (cycPrev hN j)).toFun (s (cycPrev hN j)))
    rw [cast_hom f.comp (cycNext_cycPrev hN j), f.comm]

private def orbToParHom {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}
    {A B : OrbObj R t hN} (φ : OrbHom A B) : ParHom (orbToParObj A) (orbToParObj B) where
  comp := φ.comp
  comm i (x : (A.piece i).Carrier) := by
    change (φ.comp (cycNext hN i)).toFun (A.uOp.toFun (embed A.piece i x) (cycNext hN i)) =
      B.uOp.toFun (embed B.piece i ((φ.comp i).toFun x)) (cycNext hN i)
    rw [φ.comm_u (embed A.piece i x) (cycNext hN i)]
    have heq : (fun j => (φ.comp j).toFun (embed A.piece i x j)) =
        embed B.piece i ((φ.comp i).toFun x) := by
      funext j
      by_cases h : i = j
      · subst h; rw [embed_same, embed_same]
      · rw [embed_ne A.piece h, embed_ne B.piece h, (φ.comp j).map_zero]
    rw [heq]

private theorem part1_equivalence (R : CommRingData) (t : R.Carrier) {N : Nat} (hN : 0 < N) :
    ∃ (F_obj : ParObj R t hN → OrbObj R t hN)
      (G_obj : OrbObj R t hN → ParObj R t hN)
      (F_hom : ∀ {P Q : ParObj R t hN}, ParHom P Q → OrbHom (F_obj P) (F_obj Q))
      (G_hom : ∀ {A B : OrbObj R t hN}, OrbHom A B → ParHom (G_obj A) (G_obj B)),
      (∀ P, G_obj (F_obj P) = P) ∧
      (∀ A, F_obj (G_obj A) = A) ∧
      (∀ P, F_hom (parId P) = orbId (F_obj P)) ∧
      (∀ {P Q S} (g : ParHom Q S) (f : ParHom P Q),
        F_hom (parComp g f) = orbComp (F_hom g) (F_hom f)) ∧
      (∀ A, G_hom (orbId A) = parId (G_obj A)) ∧
      (∀ {A B C} (g : OrbHom B C) (f : OrbHom A B),
        G_hom (orbComp g f) = parComp (G_hom g) (G_hom f)) ∧
      (∀ (P Q : ParObj R t hN) (f₁ f₂ : ParHom P Q), F_hom f₁ = F_hom f₂ → f₁ = f₂) ∧
      (∀ (P Q : ParObj R t hN) (φ : OrbHom (F_obj P) (F_obj Q)),
        ∃ f : ParHom P Q, F_hom f = φ) := by
  refine ⟨parToOrbObj, orbToParObj, parToOrbHom, orbToParHom,
    orbToPar_parToOrb, parToOrb_orbToPar,
    fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro P Q f₁ f₂ h
    cases f₁; cases f₂
    cases h
    rfl
  · intro P Q φ
    refine ⟨{
      comp := φ.comp
      comm := fun i x => by
        have hc := φ.comm_u (embed P.piece i x) (cycNext hN i)
        have h1 : (parShiftOp hN P.piece P.trans).toFun (embed P.piece i x) (cycNext hN i) =
            (P.trans i).toFun x := by
          rw [parShiftOp_at_cycNext, embed_same]
        have h2 : (parShiftOp hN Q.piece Q.trans).toFun
            (fun j => (φ.comp j).toFun (embed P.piece i x j)) (cycNext hN i) =
            (Q.trans i).toFun ((φ.comp i).toFun x) := by
          let s' : (directSum Q.piece).Carrier := fun j => (φ.comp j).toFun (embed P.piece i x j)
          have hs' := parShiftOp_at_cycNext hN Q.piece Q.trans s' i
          change (parShiftOp hN Q.piece Q.trans).toFun s' (cycNext hN i) =
            (Q.trans i).toFun ((φ.comp i).toFun x)
          rw [hs']
          change (Q.trans i).toFun ((φ.comp i).toFun (embed P.piece i x i)) = _
          rw [embed_same]
        change (φ.comp (cycNext hN i)).toFun
          ((parShiftOp hN P.piece P.trans).toFun (embed P.piece i x) (cycNext hN i)) =
          (parShiftOp hN Q.piece Q.trans).toFun
          (fun j => (φ.comp j).toFun (embed P.piece i x j)) (cycNext hN i) at hc
        rw [h1, h2] at hc
        exact hc
    }, rfl⟩

/-! ### 4. Parts 2 & 3: Weight-`k/N` Orbifold Twists and Pullback of Ordinary Bundles -/

private def twistTrans (R : CommRingData) (t : R.Carrier) {N : Nat}
    (E : RMod R) (k : Fin N) (i : Fin N) :
    RModHom R E E where
  toFun x := if i = k then E.smul t x else x
  map_zero := by
    by_cases h : i = k
    · simp only [if_pos h, E.smul_zero]
    · simp only [if_neg h]
  map_add x y := by
    by_cases h : i = k
    · simp only [if_pos h, E.smul_add]
    · simp only [if_neg h]
  map_smul r x := by
    by_cases h : i = k
    · simp only [if_pos h, ← E.mul_smul, R.mul_comm t r]
    · simp only [if_neg h]

private theorem twist_parIter_eval (R : CommRingData) (t : R.Carrier) {N : Nat} (hN : 0 < N)
    (E : RMod R) (k : Fin N) (i : Fin N) (x : E.Carrier) :
    ∀ (m : Nat), m ≤ N →
      parIter hN (fun _ => E) (twistTrans R t E k) m i x =
      if (k.val + N - i.val) % N < m then E.smul t x else x
  | 0, _ => rfl
  | m + 1, hm => by
      change (if cycShift hN m i = k then
        E.smul t (parIter hN (fun _ => E) (twistTrans R t E k) m i x)
      else parIter hN (fun _ => E) (twistTrans R t E k) m i x) = _
      rw [twist_parIter_eval R t hN E k i x m (by omega)]
      have hval : (cycShift hN m i).val = (i.val + m) % N := cycShift_val hN m i
      have hdist_iff : cycShift hN m i = k ↔ m = (k.val + N - i.val) % N := by
        constructor
        · intro heq
          have hv : (i.val + m) % N = k.val := by rw [← hval, heq]
          have hi := i.isLt
          have hk := k.isLt
          have hmod_im : (i.val + m) % N = if i.val + m < N then i.val + m else i.val + m - N := by
            by_cases hlt : i.val + m < N
            · rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
            · rw [if_neg hlt]
              have ha : i.val + m = (i.val + m - N) + N := by omega
              conv_lhs => rw [ha]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod_im] at hv
          by_cases hle : i.val ≤ k.val
          · have h1 : (k.val + N - i.val) % N = k.val - i.val := by
              have ha : k.val + N - i.val = (k.val - i.val) + N := by omega
              rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1]
            by_cases hlt : i.val + m < N
            · rw [if_pos hlt] at hv; omega
            · rw [if_neg hlt] at hv; omega
          · have h1 : (k.val + N - i.val) % N = k.val + N - i.val :=
              Nat.mod_eq_of_lt (by omega)
            rw [h1]
            by_cases hlt : i.val + m < N
            · rw [if_pos hlt] at hv; omega
            · rw [if_neg hlt] at hv; omega
        · intro hm_eq
          apply Fin.ext
          rw [hval, hm_eq]
          have hi := i.isLt
          have hk := k.isLt
          by_cases hle : i.val ≤ k.val
          · have h1 : (k.val + N - i.val) % N = k.val - i.val := by
              have ha : k.val + N - i.val = (k.val - i.val) + N := by omega
              rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1]
            have h2 : i.val + (k.val - i.val) = k.val := by omega
            rw [h2, Nat.mod_eq_of_lt hk]
          · have h1 : (k.val + N - i.val) % N = k.val + N - i.val :=
              Nat.mod_eq_of_lt (by omega)
            rw [h1]
            have h2 : i.val + (k.val + N - i.val) = k.val + N := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      by_cases hhit : cycShift hN m i = k
      · have hm_eq := hdist_iff.mp hhit
        rw [if_pos hhit, if_neg (by omega), if_pos (by omega)]
      · have hm_ne : m ≠ (k.val + N - i.val) % N := fun h => hhit (hdist_iff.mpr h)
        rw [if_neg hhit]
        by_cases hlt : (k.val + N - i.val) % N < m
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]

private def twistParObj (R : CommRingData) (t : R.Carrier) {N : Nat} (hN : 0 < N)
    (E : RMod R) (k : Fin N) : ParObj R t hN where
  piece := fun _ => E
  trans := twistTrans R t E k
  cycle_eq_t i x h := by
    have h1 := twist_parIter_eval R t hN E k i x N (Nat.le_refl N)
    rw [if_pos (Nat.mod_lt _ hN)] at h1
    rw [cast_const_direct h]
    exact h1

private theorem part2_pullback (R : CommRingData) (t : R.Carrier) {N : Nat} (hN : 0 < N)
    (E : RMod R) :
    ∃ A : OrbObj R t hN,
      ∃ h : A.piece = (fun _ => E),
        ∀ (s : Fin N → E.Carrier) (j : Fin N),
          (congrArg RMod.Carrier (congrFun h j)) ▸
            (A.uOp.toFun (fun i => (congrArg RMod.Carrier (congrFun h i)).symm ▸ s i) j) =
          if j.val = 0 then E.smul t (s ⟨N - 1, by omega⟩)
          else s ⟨j.val - 1, by omega⟩ := by
  let kLast : Fin N := ⟨N - 1, by omega⟩
  refine ⟨parToOrbObj (twistParObj R t hN E kLast), rfl, ?_⟩
  intro s j
  change (if cycPrev hN j = kLast then E.smul t (s (cycPrev hN j)) else s (cycPrev hN j)) =
    if j.val = 0 then E.smul t (s kLast) else s ⟨j.val - 1, by omega⟩
  have hj := j.isLt
  by_cases h0 : j.val = 0
  · have hprev : cycPrev hN j = kLast := by
      apply Fin.ext
      change (j.val + N - 1) % N = N - 1
      rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [if_pos hprev, if_pos h0, hprev]
  · have hprev : cycPrev hN j = ⟨j.val - 1, by omega⟩ := by
      apply Fin.ext
      change (j.val + N - 1) % N = j.val - 1
      have h1 : j.val + N - 1 = (j.val - 1) + N := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hne : cycPrev hN j ≠ kLast := fun h => by
      rw [hprev] at h
      have hv : j.val - 1 = N - 1 := congrArg Fin.val h
      omega
    rw [if_neg hne, if_neg h0, hprev]

private theorem part3_twists (R : CommRingData) (t : R.Carrier) {N : Nat} (hN : 0 < N)
    (E : RMod R) (k : Fin N) :
    ∃ P : ParObj R t hN,
      ∃ h : P.piece = (fun _ => E),
        ∀ (i : Fin N) (x : E.Carrier),
          (congrArg RMod.Carrier (congrFun h (cycNext hN i))) ▸
            (P.trans i).toFun ((congrArg RMod.Carrier (congrFun h i)).symm ▸ x) =
          if i = k then E.smul t x else x :=
  ⟨twistParObj R t hN E k, rfl, fun _ _ => rfl⟩

end OMA.P_mo_72815

/-- Verified constructive solution to MathOverflow 72815. -/
theorem OMA.solution : type_of% @OMA.S_mo_72815.main :=
  fun R t _ hN =>
    ⟨OMA.P_mo_72815.part1_equivalence R t hN,
     OMA.P_mo_72815.part2_pullback R t hN,
     OMA.P_mo_72815.part3_twists R t hN⟩

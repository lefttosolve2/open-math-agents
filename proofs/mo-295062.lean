import OMAStatements.S_mo_295062

namespace OMA.P_mo_295062

open OMA.S_mo_295062

/-! ## Part 1: Combinatorial Cardinality Helpers (Zero Choice) -/

private def finPredLast {n : Nat} (i : Fin (n + 1)) (h : i ≠ Fin.last n) : Fin n :=
  ⟨i.1, by
    have hlt : i.1 < n + 1 := i.2
    have hne : i.1 ≠ n := fun heq => h (Fin.ext heq)
    omega⟩

private theorem finEquiv_eq : ∀ {m n : Nat}, (Fin m ≃ Fin n) → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, e => Fin.elim0 (e.invFun ⟨0, Nat.zero_lt_succ _⟩)
  | _ + 1, 0, e => Fin.elim0 (e.toFun ⟨0, Nat.zero_lt_succ _⟩)
  | m + 1, n + 1, e => by
    let lastM : Fin (m + 1) := Fin.last m
    let lastN : Fin (n + 1) := Fin.last n
    let f : Fin m → Fin n := fun i =>
      if h : e.toFun i.castSucc = lastN then
        finPredLast (e.toFun lastM) (fun h' => by
          have hinj : i.castSucc = lastM := e.injective (h.trans h'.symm)
          have hval : i.1 = m := congrArg Fin.val hinj
          omega)
      else
        finPredLast (e.toFun i.castSucc) h
    let g : Fin n → Fin m := fun j =>
      if h : e.invFun j.castSucc = lastM then
        finPredLast (e.invFun lastN) (fun h' => by
          have hinj : j.castSucc = lastN := e.symm.injective (h.trans h'.symm)
          have hval : j.1 = n := congrArg Fin.val hinj
          omega)
      else
        finPredLast (e.invFun j.castSucc) h
    have hleft : Function.LeftInverse g f := by
      intro i
      dsimp only [f, g]
      by_cases h : e.toFun i.castSucc = lastN
      · rw [dif_pos h]
        have hlast : e.toFun lastM ≠ lastN := fun h' => by
          have hinj : i.castSucc = lastM := e.injective (h.trans h'.symm)
          have hval : i.1 = m := congrArg Fin.val hinj
          omega
        have hcast : (finPredLast (e.toFun lastM) hlast).castSucc = e.toFun lastM := Fin.ext rfl
        have hinv : e.invFun (finPredLast (e.toFun lastM) hlast).castSucc = lastM := by
          rw [hcast]; exact e.left_inv lastM
        rw [dif_pos hinv]
        apply Fin.ext
        dsimp only [finPredLast]
        have h2 : e.invFun lastN = i.castSucc := by rw [← h]; exact e.left_inv i.castSucc
        exact congrArg Fin.val h2
      · rw [dif_neg h]
        have hcast : (finPredLast (e.toFun i.castSucc) h).castSucc = e.toFun i.castSucc := Fin.ext rfl
        have hinv : e.invFun (finPredLast (e.toFun i.castSucc) h).castSucc = i.castSucc := by
          rw [hcast]; exact e.left_inv i.castSucc
        have hne : e.invFun (finPredLast (e.toFun i.castSucc) h).castSucc ≠ lastM := by
          rw [hinv]
          intro hEq
          have hval : i.1 = m := congrArg Fin.val hEq
          omega
        rw [dif_neg hne]
        apply Fin.ext
        dsimp only [finPredLast]
        exact congrArg Fin.val hinv
    have hright : Function.RightInverse g f := by
      intro j
      dsimp only [f, g]
      by_cases h : e.invFun j.castSucc = lastM
      · rw [dif_pos h]
        have hlast : e.invFun lastN ≠ lastM := fun h' => by
          have hinj : j.castSucc = lastN := e.symm.injective (h.trans h'.symm)
          have hval : j.1 = n := congrArg Fin.val hinj
          omega
        have hcast : (finPredLast (e.invFun lastN) hlast).castSucc = e.invFun lastN := Fin.ext rfl
        have hto : e.toFun (finPredLast (e.invFun lastN) hlast).castSucc = lastN := by
          rw [hcast]; exact e.right_inv lastN
        rw [dif_pos hto]
        apply Fin.ext
        dsimp only [finPredLast]
        have h2 : e.toFun lastM = j.castSucc := by rw [← h]; exact e.right_inv j.castSucc
        exact congrArg Fin.val h2
      · rw [dif_neg h]
        have hcast : (finPredLast (e.invFun j.castSucc) h).castSucc = e.invFun j.castSucc := Fin.ext rfl
        have hto : e.toFun (finPredLast (e.invFun j.castSucc) h).castSucc = j.castSucc := by
          rw [hcast]; exact e.right_inv j.castSucc
        have hne : e.toFun (finPredLast (e.invFun j.castSucc) h).castSucc ≠ lastN := by
          rw [hto]
          intro hEq
          have hval : j.1 = n := congrArg Fin.val hEq
          omega
        rw [dif_neg hne]
        apply Fin.ext
        dsimp only [finPredLast]
        exact congrArg Fin.val hto
    exact congrArg Nat.succ (finEquiv_eq ⟨f, g, hleft, hright⟩)

private def finBoolEquiv : ∀ n : Nat, (Fin n → Bool) ≃ Fin (2 ^ n)
  | 0 =>
    { toFun := fun _ => ⟨0, by decide⟩
      invFun := fun _ => Fin.elim0
      left_inv := fun f => funext fun i => Fin.elim0 i
      right_inv := fun x => Fin.ext (by omega) }
  | n + 1 =>
    let ih := finBoolEquiv n
    let z0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    { toFun := fun f =>
        let r := ih.toFun (fun i => f i.succ)
        ⟨(if f z0 then 2 ^ n else 0) + r.1, by
          have hr : r.1 < 2 ^ n := r.2
          have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
            rw [Nat.pow_succ]; omega
          cases f z0 <;> simp <;> omega⟩
      invFun := fun x i =>
        if h : i.1 = 0 then
          decide (2 ^ n ≤ x.1)
        else
          ih.invFun ⟨x.1 % 2 ^ n, Nat.mod_lt x.1 (Nat.pow_pos (by decide))⟩
            ⟨i.1 - 1, by omega⟩
      left_inv := fun f => by
        funext i
        dsimp only
        have hr : (ih.toFun (fun j => f j.succ)).1 < 2 ^ n := (ih.toFun _).2
        by_cases h0 : i.1 = 0
        · rw [dif_pos h0]
          have hi : i = z0 := Fin.ext h0
          rw [hi]
          by_cases hf0 : f z0 = true
          · exact (decide_eq_true (by rw [hf0, if_pos rfl]; exact Nat.le_add_right _ _)).trans hf0.symm
          · have hf0' : f z0 = false := by
              cases h : f z0
              · rfl
              · exact absurd h hf0
            exact (decide_eq_false (by rw [hf0', if_neg (by decide), Nat.zero_add]; exact Nat.not_le.mpr hr)).trans hf0'.symm
        · rw [dif_neg h0]
          have hmod :
              ((if f z0 then 2 ^ n else 0) +
                (ih.toFun (fun j => f j.succ)).1) % 2 ^ n =
              (ih.toFun (fun j => f j.succ)).1 := by
            by_cases hf0 : f z0 = true
            · rw [hf0, if_pos rfl, Nat.add_mod_left]
              exact Nat.mod_eq_of_lt hr
            · rw [if_neg hf0, Nat.zero_add]
              exact Nat.mod_eq_of_lt hr
          have hfin :
              (⟨((if f z0 then 2 ^ n else 0) +
                  (ih.toFun (fun j => f j.succ)).1) % 2 ^ n,
                Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (2 ^ n)) =
              ih.toFun (fun j => f j.succ) := Fin.ext hmod
          rw [hfin, ih.left_inv]
          have hsucc : (⟨i.1 - 1, by omega⟩ : Fin n).succ = i :=
            Fin.ext (show (i.1 - 1) + 1 = i.1 by omega)
          exact congrArg f hsucc
      right_inv := fun x => by
        apply Fin.ext
        dsimp only
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
        have hx : x.1 < 2 ^ n + 2 ^ n := hpow ▸ x.2
        have htail :
            (fun j : Fin n =>
              if h : j.succ.1 = 0 then decide (2 ^ n ≤ x.1)
              else ih.invFun ⟨x.1 % 2 ^ n, Nat.mod_lt x.1 (Nat.pow_pos (by decide))⟩
                ⟨j.succ.1 - 1, by change j.1 + 1 - 1 < n; omega⟩) =
            ih.invFun ⟨x.1 % 2 ^ n, Nat.mod_lt x.1 (Nat.pow_pos (by decide))⟩ := by
          funext j
          rw [dif_neg (show j.succ.1 ≠ 0 from Nat.succ_ne_zero j.1)]
          exact congrArg (ih.invFun _) (Fin.ext (Nat.succ_sub_one j.1))
        rw [htail, ih.right_inv]
        dsimp only
        have hhead :
            (if h : z0.1 = 0 then decide (2 ^ n ≤ x.1)
             else ih.invFun ⟨x.1 % 2 ^ n, Nat.mod_lt x.1 (Nat.pow_pos (by decide))⟩
               ⟨z0.1 - 1, by exfalso; exact h rfl⟩) = decide (2 ^ n ≤ x.1) := dif_pos rfl
        by_cases hge : 2 ^ n ≤ x.1
        · have ht : (if h : z0.1 = 0 then decide (2 ^ n ≤ x.1)
             else ih.invFun ⟨x.1 % 2 ^ n, Nat.mod_lt x.1 (Nat.pow_pos (by decide))⟩
               ⟨z0.1 - 1, by exfalso; exact h rfl⟩) = true := hhead.trans (decide_eq_true hge)
          rw [if_pos ht]
          have hsub : x.1 % 2 ^ n = x.1 - 2 ^ n := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (show x.1 - 2 ^ n < 2 ^ n by omega)]
          rw [hsub]
          omega
        · have hf : ¬ ((if h : z0.1 = 0 then decide (2 ^ n ≤ x.1)
             else ih.invFun ⟨x.1 % 2 ^ n, Nat.mod_lt x.1 (Nat.pow_pos (by decide))⟩
               ⟨z0.1 - 1, by exfalso; exact h rfl⟩) = true) := by
            rw [hhead, decide_eq_false hge]; decide
          rw [if_neg hf, Nat.zero_add]
          exact Nat.mod_eq_of_lt (show x.1 < 2 ^ n by omega) }

private theorem pow_two_inj : ∀ {a b : Nat}, 2 ^ a = 2 ^ b → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => by
    have hpos : 1 ≤ 2 ^ b := Nat.pow_pos (by decide)
    rw [Nat.pow_zero, Nat.pow_succ] at h
    omega
  | a + 1, 0, h => by
    have hpos : 1 ≤ 2 ^ a := Nat.pow_pos (by decide)
    rw [Nat.pow_zero, Nat.pow_succ] at h
    omega
  | a + 1, b + 1, h => by
    rw [Nat.pow_succ, Nat.pow_succ] at h
    have hab : 2 ^ a = 2 ^ b := by omega
    exact congrArg Nat.succ (pow_two_inj hab)

private theorem finBool_equiv_eq {a b : Nat} (e : (Fin a → Bool) ≃ (Fin b → Bool)) : a = b :=
  pow_two_inj (finEquiv_eq ((finBoolEquiv a).symm.trans (e.trans (finBoolEquiv b))))

/-! ## Part 2: Exact Category & `K0` Comparison Lemmas -/

private theorem iso_ext {C : ExactCat} {A B : C.Obj} {e₁ e₂ : Iso C A B}
    (h : e₁.hom = e₂.hom) : e₁ = e₂ := by
  have hinv : e₁.inv = e₂.inv := by
    calc
      e₁.inv = C.comp e₁.inv (C.id B) := (C.comp_id e₁.inv).symm
      _ = C.comp e₁.inv (C.comp e₂.hom e₂.inv) := by rw [e₂.hom_inv]
      _ = C.comp (C.comp e₁.inv e₁.hom) e₂.inv := by rw [← C.comp_assoc, h]
      _ = C.comp (C.id A) e₂.inv := by rw [e₁.inv_hom]
      _ = e₂.inv := C.id_comp e₂.inv
  cases e₁; cases e₂
  cases h; cases hinv
  rfl

private theorem s2Iso_ext {C : ExactCat} {E F : S2Obj C} {u v : S2Iso C E F}
    (hA : u.isoA.hom = v.isoA.hom)
    (hB : u.isoB.hom = v.isoB.hom)
    (hD : u.isoD.hom = v.isoD.hom) : u = v := by
  have hiA : u.isoA = v.isoA := iso_ext hA
  have hiB : u.isoB = v.isoB := iso_ext hB
  have hiD : u.isoD = v.isoD := iso_ext hD
  cases u; cases v
  cases hiA; cases hiB; cases hiD
  rfl

private def isoOfSplitExact (C : ExactCat) {A B D : C.Obj}
    (i : C.Hom A B) (p : C.Hom B D) (hex : C.IsExact i p)
    (r : C.Hom B A) (s : C.Hom D B)
    (hri : C.comp r i = C.id A) (hps : C.comp p s = C.id D)
    (hrs : C.comp r s = C.zeroHom D A)
    (hsum : C.add (C.comp i r) (C.comp s p) = C.id B) :
    Iso C B (C.biproduct A D) where
  hom := C.add (C.comp (C.inl A D) r) (C.comp (C.inr A D) p)
  inv := C.add (C.comp i (C.fst A D)) (C.comp s (C.snd A D))
  hom_inv := by
    have hpi : C.comp p i = C.zeroHom A D := C.exact_comp_zero hex
    rw [C.add_comp, C.comp_add, C.comp_add]
    simp only [C.comp_assoc]
    rw [← C.comp_assoc r i, hri, C.id_comp]
    rw [← C.comp_assoc r s, hrs, C.comp_zero, C.zero_comp]
    rw [← C.comp_assoc p i, hpi, C.comp_zero, C.zero_comp]
    rw [← C.comp_assoc p s, hps, C.id_comp]
    rw [C.add_comm _ (C.zeroHom _ _), C.zero_add, C.zero_add]
    exact C.biproduct_id A D
  inv_hom := by
    rw [C.add_comp, C.comp_add, C.comp_add]
    simp only [C.comp_assoc]
    rw [← C.comp_assoc (C.fst A D) (C.inl A D), C.fst_inl, C.id_comp]
    rw [← C.comp_assoc (C.fst A D) (C.inr A D), C.fst_inr, C.comp_zero, C.zero_comp]
    rw [← C.comp_assoc (C.snd A D) (C.inl A D), C.snd_inl, C.comp_zero, C.zero_comp]
    rw [← C.comp_assoc (C.snd A D) (C.inr A D), C.snd_inr, C.id_comp]
    rw [C.add_comm _ (C.zeroHom _ _), C.zero_add, C.zero_add]
    exact hsum

private theorem compK0_bijective_of_split (C : ExactCat) (hsplit : AllExactSplit C) :
    Function.Bijective (compK0 C) := by
  have hrel : ∀ {x y : C.Obj × C.Obj}, ExactRel C x y → MonoidalRel C x y := by
    intro x y h
    induction h with
    | refl x => exact MonoidalRel.refl x
    | symm _ ih => exact MonoidalRel.symm ih
    | trans _ _ ih1 ih2 => exact MonoidalRel.trans ih1 ih2
    | iso h1 h2 => exact MonoidalRel.iso h1 h2
    | cancel A B E => exact MonoidalRel.cancel A B E
    | add_cong _ _ ih1 ih2 => exact MonoidalRel.add_cong ih1 ih2
    | exact i p hex =>
      rcases hsplit i p hex with ⟨r, s, hri, hps, hrs, hsum⟩
      exact MonoidalRel.iso
        ⟨isoOfSplitExact C i p hex r s hri hps hrs hsum⟩
        ⟨Iso.refl C C.zeroObj⟩
  let inv : K0Exact C → K0Monoidal C :=
    Quot.lift (k0MonMk C) (fun _ _ h => Quot.sound (hrel h))
  have hleft : ∀ x : K0Monoidal C, inv (compK0 C x) = x := by
    intro x
    exact Quot.inductionOn x fun _ => rfl
  refine ⟨fun x₁ x₂ h => by rw [← hleft x₁, ← hleft x₂, h], ?_⟩
  intro y
  exact Quot.inductionOn y fun p => ⟨k0MonMk C p, rfl⟩

/-! ## Part 3: Level-2 Comparison & Upper-Triangular Unipotent Decomposition -/

private theorem shearIso_zero (C : ExactCat) (A D : C.Obj) :
    shearIso C A D (C.zeroHom D A) = S2Iso.id C (phi2Obj C A D) := by
  refine s2Iso_ext rfl ?_ rfl
  dsimp only [shearIso, S2Iso.id, phi2Obj, Iso.refl]
  rw [C.comp_zero, C.zero_comp, C.add_comm, C.zero_add]

private theorem shearIso_add (C : ExactCat) (A D : C.Obj) (h₁ h₂ : C.Hom D A) :
    shearIso C A D (C.add h₁ h₂) =
      S2Iso.comp C (shearIso C A D h₁) (shearIso C A D h₂) := by
  refine s2Iso_ext ?_ ?_ ?_
  · dsimp only [shearIso, S2Iso.comp, Iso.trans, Iso.refl]
    exact (C.id_comp (C.id A)).symm
  · dsimp only [shearIso, S2Iso.comp, Iso.trans, phi2Obj]
    rw [C.add_comp h₁ h₂, C.comp_add (C.inl A D)]
    rw [C.comp_add (C.add (C.id (C.biproduct A D)) (C.comp (C.inl A D) (C.comp h₁ (C.snd A D))))]
    rw [C.comp_id, C.add_comp (C.id (C.biproduct A D)), C.id_comp]
    have hnil : C.comp (C.comp (C.inl A D) (C.comp h₁ (C.snd A D)))
        (C.comp (C.inl A D) (C.comp h₂ (C.snd A D))) =
        C.zeroHom (C.biproduct A D) (C.biproduct A D) := by
      rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc (C.snd A D), C.snd_inl,
          C.comp_zero, C.zero_comp, C.zero_comp]
    rw [hnil, C.add_comm _ (C.zeroHom _ _), C.zero_add, C.add_assoc]
  · dsimp only [shearIso, S2Iso.comp, Iso.trans, Iso.refl]
    exact (C.id_comp (C.id D)).symm

private theorem autS2_unique_factorization (C : ExactCat) (A D : C.Obj)
    (u : S2Iso C (phi2Obj C A D) (phi2Obj C A D)) :
    ∃! h : C.Hom D A,
      u = S2Iso.comp C (shearIso C A D h) (phi2Iso C (retract2Iso C u)) := by
  let α : C.Hom A A := u.isoA.hom
  let b : C.Hom (C.biproduct A D) (C.biproduct A D) := u.isoB.hom
  let γ : C.Hom D D := u.isoD.hom
  let γinv : C.Hom D D := u.isoD.inv
  have hγ_inv_hom : C.comp γinv γ = C.id D := u.isoD.inv_hom
  have hγ_hom_inv : C.comp γ γinv = C.id D := u.isoD.hom_inv
  have hL : C.comp b (C.inl A D) = C.comp (C.inl A D) α := u.comm_left
  have hR : C.comp (C.snd A D) b = C.comp γ (C.snd A D) := u.comm_right
  let h₀ : C.Hom D A := C.comp (C.fst A D) (C.comp b (C.comp (C.inr A D) γinv))
  have hcomp_shear : ∀ h : C.Hom D A,
      C.comp (C.add (C.id (C.biproduct A D)) (C.comp (C.inl A D) (C.comp h (C.snd A D))))
        (biproductMap C α γ) =
      C.add (biproductMap C α γ)
        (C.comp (C.inl A D) (C.comp (C.comp h γ) (C.snd A D))) := by
    intro h
    unfold biproductMap
    rw [C.add_comp, C.id_comp]
    congr 1
    rw [C.comp_add]
    simp only [C.comp_assoc]
    rw [← C.comp_assoc (C.snd A D) (C.inl A D), C.snd_inl, C.comp_zero, C.zero_comp, C.zero_comp,
        C.zero_add]
    rw [← C.comp_assoc (C.snd A D) (C.inr A D), C.snd_inr, C.id_comp]
  refine ⟨h₀, ?_, ?_⟩
  · refine s2Iso_ext ?_ ?_ ?_
    · dsimp only [S2Iso.comp, Iso.trans, shearIso, phi2Iso, retract2Iso, Iso.refl]
      exact (C.id_comp α).symm
    · change b = C.comp (C.add (C.id (C.biproduct A D)) (C.comp (C.inl A D) (C.comp h₀ (C.snd A D))))
        (biproductMap C α γ)
      rw [hcomp_shear h₀]
      have hh₀ : C.comp h₀ γ = C.comp (C.fst A D) (C.comp b (C.inr A D)) := by
        dsimp only [h₀]
        rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, hγ_inv_hom, C.comp_id]
      rw [hh₀]
      have hR_inr : C.comp (C.snd A D) (C.comp b (C.inr A D)) = γ := by
        rw [← C.comp_assoc, hR, C.comp_assoc, C.snd_inr, C.comp_id]
      calc
        b = C.comp b (C.id (C.biproduct A D)) := (C.comp_id b).symm
        _ = C.comp b (C.add (C.comp (C.inl A D) (C.fst A D)) (C.comp (C.inr A D) (C.snd A D))) := by
              rw [C.biproduct_id A D]
        _ = C.add (C.comp (C.comp b (C.inl A D)) (C.fst A D))
                  (C.comp (C.comp b (C.inr A D)) (C.snd A D)) := by
              rw [C.comp_add, C.comp_assoc, C.comp_assoc]
        _ = C.add (C.comp (C.inl A D) (C.comp α (C.fst A D)))
                  (C.comp (C.comp (C.id (C.biproduct A D)) (C.comp b (C.inr A D))) (C.snd A D)) := by
              rw [hL, C.comp_assoc, C.id_comp]
        _ = C.add (C.comp (C.inl A D) (C.comp α (C.fst A D)))
                  (C.comp (C.add
                    (C.comp (C.inl A D) (C.comp (C.fst A D) (C.comp b (C.inr A D))))
                    (C.comp (C.inr A D) (C.comp (C.snd A D) (C.comp b (C.inr A D)))))
                    (C.snd A D)) := by
              rw [← C.biproduct_id A D, C.add_comp, C.comp_assoc, C.comp_assoc]
        _ = C.add (C.comp (C.inl A D) (C.comp α (C.fst A D)))
                  (C.add
                    (C.comp (C.inl A D) (C.comp (C.comp (C.fst A D) (C.comp b (C.inr A D))) (C.snd A D)))
                    (C.comp (C.inr A D) (C.comp γ (C.snd A D)))) := by
              rw [hR_inr, C.add_comp]; simp only [C.comp_assoc]
        _ = C.add (biproductMap C α γ)
                  (C.comp (C.inl A D) (C.comp (C.comp (C.fst A D) (C.comp b (C.inr A D))) (C.snd A D))) := by
              unfold biproductMap
              rw [C.add_comm (C.comp (C.inl A D) (C.comp (C.comp (C.fst A D) (C.comp b (C.inr A D))) (C.snd A D))),
                  ← C.add_assoc]
    · dsimp only [S2Iso.comp, Iso.trans, shearIso, phi2Iso, retract2Iso, Iso.refl]
      exact (C.id_comp γ).symm
  · intro h hu
    have hB : b = C.add (biproductMap C α γ)
        (C.comp (C.inl A D) (C.comp (C.comp h γ) (C.snd A D))) := by
      have hB' : b = C.comp (C.add (C.id (C.biproduct A D)) (C.comp (C.inl A D) (C.comp h (C.snd A D))))
          (biproductMap C α γ) := congrArg (fun w => w.isoB.hom) hu
      exact hB'.trans (hcomp_shear h)
    dsimp only [h₀]
    rw [hB]
    unfold biproductMap
    rw [C.add_comp, C.add_comp, C.comp_add, C.comp_add]
    simp only [C.comp_assoc]
    rw [← C.comp_assoc (C.fst A D) (C.inl A D), C.fst_inl, C.id_comp]
    rw [← C.comp_assoc (C.fst A D) (C.inr A D), C.fst_inr, C.comp_zero, C.zero_comp]
    rw [← C.comp_assoc (C.fst A D) (C.inr A D), C.fst_inr, C.comp_zero]
    rw [C.zero_add, C.zero_add]
    rw [← C.comp_assoc (C.fst A D) (C.inl A D), C.fst_inl, C.id_comp]
    rw [← C.comp_assoc (C.snd A D) (C.inr A D), C.snd_inr, C.id_comp]
    rw [hγ_hom_inv, C.comp_id]

private theorem phi2_essSurj_of_split (C : ExactCat) (hsplit : AllExactSplit C)
    (E : S2Obj C) : Nonempty (S2Iso C (phi2Obj C E.A E.D) E) := by
  rcases hsplit E.i E.p E.exact with ⟨r, s, hri, hps, hrs, hsum⟩
  let eB : Iso C (C.biproduct E.A E.D) E.B :=
    (isoOfSplitExact C E.i E.p E.exact r s hri hps hrs hsum).symm
  refine ⟨{
    isoA := Iso.refl C E.A
    isoB := eB
    isoD := Iso.refl C E.D
    comm_left := by
      dsimp only [eB, Iso.symm, isoOfSplitExact, phi2Obj, Iso.refl]
      rw [C.add_comp, C.comp_assoc, C.fst_inl, C.comp_id,
          C.comp_assoc, C.snd_inl, C.zero_comp, C.add_comm, C.zero_add]
    comm_right := by
      dsimp only [eB, Iso.symm, isoOfSplitExact, phi2Obj, Iso.refl]
      rw [C.comp_add, ← C.comp_assoc, C.exact_comp_zero E.exact, C.comp_zero, C.zero_add,
          ← C.comp_assoc, hps, C.id_comp]
  }⟩

/-! ## Part 4: Positive Witness (`f2VecCat`) -/

private theorem f2Lin_ext {n m : Nat} {f g : F2Lin n m}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  have hfun : _ = _ := funext h
  cases hfun
  rfl

private theorem f2VecCat_allExactSplit : AllExactSplit f2VecCat := by
  intro A B D i p h
  rcases h with ⟨r, s, hri, hps, hrs, hsum⟩
  refine ⟨r, s, f2Lin_ext hri, f2Lin_ext hps, f2Lin_ext hrs,
    f2Lin_ext fun z => funext fun j => hsum z j⟩

private theorem f2_iso_eq {n m : Nat} (e : Iso f2VecCat n m) : n = m :=
  finBool_equiv_eq
    { toFun := e.hom.toFun
      invFun := e.inv.toFun
      left_inv := fun x => congrFun (congrArg F2Lin.toFun e.inv_hom) x
      right_inv := fun y => congrFun (congrArg F2Lin.toFun e.hom_inv) y }

private theorem f2VecCat_k0_nonDegenerate :
    k0MonMk f2VecCat (f2One, f2Zero) ≠ k0MonMk f2VecCat (f2Zero, f2Zero) := by
  let rankDiff : Nat × Nat → Int := fun p => (p.1 : Int) - (p.2 : Int)
  have hinv : ∀ {x y : f2VecCat.Obj × f2VecCat.Obj},
      MonoidalRel f2VecCat x y → rankDiff x = rankDiff y := by
    intro x y h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | iso h1 h2 =>
      rcases h1 with ⟨e1⟩
      rcases h2 with ⟨e2⟩
      have h1' := f2_iso_eq e1
      have h2' := f2_iso_eq e2
      dsimp only [rankDiff]
      rw [h1', h2']
    | cancel A B E =>
      dsimp only [rankDiff, f2VecCat]
      omega
    | add_cong _ _ ih1 ih2 =>
      dsimp only [rankDiff, f2VecCat] at ih1 ih2 ⊢
      omega
  let φ : K0Monoidal f2VecCat → Int := Quot.lift rankDiff (fun _ _ h => hinv h)
  intro heq
  have h1 : φ (k0MonMk f2VecCat (f2One, f2Zero)) = φ (k0MonMk f2VecCat (f2Zero, f2Zero)) :=
    congrArg φ heq
  change (1 : Int) - 0 = 0 - 0 at h1
  omega

private theorem f2VecCat_nontrivial_shear :
    ∃ h : f2VecCat.Hom f2One f2One,
      shearIso f2VecCat f2One f2One h ≠
        S2Iso.id f2VecCat (phi2Obj f2VecCat f2One f2One) := by
  refine ⟨f2VecCat.id f2One, ?_⟩
  intro heq
  have hB : ((shearIso f2VecCat f2One f2One (f2VecCat.id f2One)).isoB.hom : F2Lin (1 + 1) (1 + 1)) =
      (S2Iso.id f2VecCat (phi2Obj f2VecCat f2One f2One)).isoB.hom :=
    congrArg (fun u => u.isoB.hom) heq
  let z : Fin (1 + 1) → Bool := fun k => decide (k.1 = 1)
  have hz := congrFun (congrFun (congrArg F2Lin.toFun hB) z) (⟨0, by decide⟩ : Fin (1 + 1))
  exact absurd hz (by decide)

/-! ## Part 5: Negative Witness (`z4ModCat`) -/

private def z4C2 : z4ModCat.Obj := ((1, 0) : Nat × Nat)

private def z4Inc : z4ModCat.Hom z4C2 z4C4 where
  toFun x :=
    (Fin.elim0, fun _ => ⟨(2 * (x.1 ⟨0, by decide⟩).1) % 4, Nat.mod_lt _ (by decide)⟩)
  map_zero := by
    apply Prod.ext
    · funext i; exact Fin.elim0 i
    · funext j; apply Fin.ext; rfl
  map_add x y := by
    apply Prod.ext
    · funext i; exact Fin.elim0 i
    · funext j; apply Fin.ext; dsimp [z4Add]
      have h1 := (x.1 ⟨0, by decide⟩).2
      have h2 := (y.1 ⟨0, by decide⟩).2
      omega

private def z4Proj : z4ModCat.Hom z4C4 z4C2 where
  toFun y :=
    (fun _ => ⟨(y.2 ⟨0, by decide⟩).1 % 2, Nat.mod_lt _ (by decide)⟩, Fin.elim0)
  map_zero := by
    apply Prod.ext
    · funext i; apply Fin.ext; rfl
    · funext j; exact Fin.elim0 j
  map_add x y := by
    apply Prod.ext
    · funext i; apply Fin.ext; dsimp [z4Add]
      have h1 := (x.2 ⟨0, by decide⟩).2
      have h2 := (y.2 ⟨0, by decide⟩).2
      omega
    · funext j; exact Fin.elim0 j

private theorem z4Seq_isExact : z4ModCat.IsExact z4Inc z4Proj := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    apply Prod.ext
    · funext i; apply Fin.ext; dsimp [z4Inc, z4Proj, z4Zero]
      have h1 := (x.1 ⟨0, by decide⟩).2
      omega
    · funext j; exact Fin.elim0 j
  · intro x₁ x₂ hx
    apply Prod.ext
    · funext i
      have hi : i = ⟨0, by decide⟩ := Fin.ext (show i.1 = 0 by have := i.2; dsimp [z4C2] at this; omega)
      rw [hi]
      have hval := congrArg Fin.val (congrFun (congrArg Prod.snd hx) ⟨0, by decide⟩)
      dsimp [z4Inc] at hval
      apply Fin.ext
      have h1 := (x₁.1 ⟨0, by decide⟩).2
      have h2 := (x₂.1 ⟨0, by decide⟩).2
      omega
    · funext j; exact Fin.elim0 j
  · intro y
    refine ⟨(Fin.elim0, fun _ => ⟨(y.1 ⟨0, by decide⟩).1, by
      have h1 := (y.1 ⟨0, by decide⟩).2; omega⟩), ?_⟩
    apply Prod.ext
    · funext i
      have hi : i = ⟨0, by decide⟩ := Fin.ext (show i.1 = 0 by have := i.2; dsimp [z4C2] at this; omega)
      rw [hi]
      apply Fin.ext; dsimp [z4Proj]
      have h1 := (y.1 ⟨0, by decide⟩).2
      omega
    · funext j; exact Fin.elim0 j
  · intro z hz
    have hz0 := congrArg Fin.val (congrFun (congrArg Prod.fst hz) ⟨0, by decide⟩)
    dsimp [z4Proj, z4Zero] at hz0
    refine ⟨(fun _ => ⟨(z.2 ⟨0, by decide⟩).1 / 2, by
      have h1 := (z.2 ⟨0, by decide⟩).2; omega⟩, Fin.elim0), ?_⟩
    apply Prod.ext
    · funext i; exact Fin.elim0 i
    · funext j
      have hj : j = ⟨0, by decide⟩ := Fin.ext (show j.1 = 0 by have := j.2; dsimp [z4C4] at this; omega)
      rw [hj]
      apply Fin.ext; dsimp [z4Inc]
      have h1 := (z.2 ⟨0, by decide⟩).2
      omega

private theorem z4ModCat_not_allExactSplit : ¬ AllExactSplit z4ModCat := by
  intro hsplit
  rcases hsplit z4Inc z4Proj z4Seq_isExact with ⟨_, s, _, hps, _, _⟩
  let x₀ : Z4Carrier z4C2 := (fun _ => ⟨1, by decide⟩, Fin.elim0)
  have hx₀_add : z4Add x₀ x₀ = z4Zero z4C2 := by
    apply Prod.ext
    · funext i; apply Fin.ext; dsimp [z4Add, z4Zero, x₀]
    · funext j; exact Fin.elim0 j
  have hs2 : z4Add (s.toFun x₀) (s.toFun x₀) = z4Zero z4C4 := by
    rw [← s.map_add x₀ x₀, hx₀_add, s.map_zero]
  let v : Nat := ((s.toFun x₀).2 ⟨0, by decide⟩).1
  have hval2 : (v + v) % 4 = 0 :=
    congrArg Fin.val (congrFun (congrArg Prod.snd hs2) ⟨0, by decide⟩)
  have hps_x₀ := congrFun (congrArg Z4Hom.toFun hps) x₀
  have hvalp : v % 2 = 1 :=
    congrArg Fin.val (congrFun (congrArg Prod.fst hps_x₀) ⟨0, by decide⟩)
  have hlt : v < 4 := ((s.toFun x₀).2 ⟨0, by decide⟩).2
  omega

private def z4DoubleProj (p : Nat × Nat) (x : Z4Carrier p) : Fin p.2 → Bool :=
  fun j => decide ((x.2 j).1 = 2)

private def z4DoubleEmbed (p : Nat × Nat) (u : Fin p.2 → Bool) : Z4Carrier p :=
  (fun _ => ⟨0, by decide⟩, fun j => if u j then ⟨2, by decide⟩ else ⟨0, by decide⟩)

private def z4HalfEmbed (p : Nat × Nat) (u : Fin p.2 → Bool) : Z4Carrier p :=
  (fun _ => ⟨0, by decide⟩, fun j => if u j then ⟨1, by decide⟩ else ⟨0, by decide⟩)

private theorem z4DoubleEmbed_eq_add (p : Nat × Nat) (u : Fin p.2 → Bool) :
    z4DoubleEmbed p u = z4Add (z4HalfEmbed p u) (z4HalfEmbed p u) := by
  apply Prod.ext
  · funext i; apply Fin.ext; rfl
  · funext j; apply Fin.ext; dsimp [z4DoubleEmbed, z4HalfEmbed, z4Add]
    cases u j <;> rfl

private theorem z4DoubleEmbed_proj_of_double (p : Nat × Nat) (y : Z4Carrier p) :
    z4DoubleEmbed p (z4DoubleProj p (z4Add y y)) = z4Add y y := by
  apply Prod.ext
  · funext i; apply Fin.ext; dsimp [z4DoubleEmbed, z4Add]
    have h := (y.1 i).2
    omega
  · funext j; apply Fin.ext; dsimp [z4DoubleEmbed, z4DoubleProj, z4Add]
    have h := (y.2 j).2
    by_cases h2 : ((y.2 j).1 + (y.2 j).1) % 4 = 2
    · simp [h2]
    · simp [h2]; omega

private theorem z4_iso_snd_eq {p q : Nat × Nat} (e : Iso z4ModCat p q) : p.2 = q.2 := by
  let f : Z4Hom p q := e.hom
  let g : Z4Hom q p := e.inv
  have hgf : ∀ x, g.toFun (f.toFun x) = x :=
    fun x => congrFun (congrArg Z4Hom.toFun e.inv_hom) x
  have hfg : ∀ y, f.toFun (g.toFun y) = y :=
    fun y => congrFun (congrArg Z4Hom.toFun e.hom_inv) y
  have hhom_double : ∀ u : Fin p.2 → Bool,
      z4DoubleEmbed q (z4DoubleProj q (f.toFun (z4DoubleEmbed p u))) =
        f.toFun (z4DoubleEmbed p u) := by
    intro u
    rw [z4DoubleEmbed_eq_add p u, f.map_add]
    exact z4DoubleEmbed_proj_of_double q (f.toFun (z4HalfEmbed p u))
  have hinv_double : ∀ v : Fin q.2 → Bool,
      z4DoubleEmbed p (z4DoubleProj p (g.toFun (z4DoubleEmbed q v))) =
        g.toFun (z4DoubleEmbed q v) := by
    intro v
    rw [z4DoubleEmbed_eq_add q v, g.map_add]
    exact z4DoubleEmbed_proj_of_double p (g.toFun (z4HalfEmbed q v))
  have hproj_embed : ∀ (r : Nat × Nat) (u : Fin r.2 → Bool),
      z4DoubleProj r (z4DoubleEmbed r u) = u := by
    intro r u; funext j; dsimp [z4DoubleProj, z4DoubleEmbed]
    by_cases h : u j = true <;> simp [h]
  exact finBool_equiv_eq
    { toFun := fun u => z4DoubleProj q (f.toFun (z4DoubleEmbed p u))
      invFun := fun v => z4DoubleProj p (g.toFun (z4DoubleEmbed q v))
      left_inv := fun u => by
        dsimp only
        rw [hhom_double u, hgf, hproj_embed]
      right_inv := fun v => by
        dsimp only
        rw [hinv_double v, hfg, hproj_embed] }

private theorem z4ModCat_k0Mon_neq :
    k0MonMk z4ModCat (z4C4, z4ZeroObj) ≠ k0MonMk z4ModCat (z4C2C2, z4ZeroObj) := by
  let inv4 : (Nat × Nat) × (Nat × Nat) → Int := fun p => (p.1.2 : Int) - (p.2.2 : Int)
  have hinv : ∀ {x y : z4ModCat.Obj × z4ModCat.Obj},
      MonoidalRel z4ModCat x y → inv4 x = inv4 y := by
    intro x y h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | iso h1 h2 =>
      rcases h1 with ⟨e1⟩
      rcases h2 with ⟨e2⟩
      have h1' := z4_iso_snd_eq e1
      have h2' := z4_iso_snd_eq e2
      dsimp only [inv4]
      rw [h1', h2']
    | cancel A B E =>
      dsimp only [inv4, z4ModCat]
      omega
    | add_cong _ _ ih1 ih2 =>
      dsimp only [inv4, z4ModCat] at ih1 ih2 ⊢
      omega
  let φ : K0Monoidal z4ModCat → Int := Quot.lift inv4 (fun _ _ h => hinv h)
  intro heq
  have h1 := congrArg φ heq
  change (1 : Int) - 0 = 0 - 0 at h1
  omega

private theorem z4ModCat_compK0_eq :
    compK0 z4ModCat (k0MonMk z4ModCat (z4C4, z4ZeroObj)) =
      compK0 z4ModCat (k0MonMk z4ModCat (z4C2C2, z4ZeroObj)) :=
  Quot.sound (ExactRel.exact z4Inc z4Proj z4Seq_isExact)

end OMA.P_mo_295062

theorem OMA.solution : type_of% @OMA.S_mo_295062.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C
    refine ⟨rfl, ?_, ?_, OMA.P_mo_295062.compK0_bijective_of_split C⟩
    · intro x y
      exact Quot.inductionOn x fun p => Quot.inductionOn y fun q => rfl
    · intro y
      exact Quot.inductionOn y fun p => ⟨OMA.S_mo_295062.k0MonMk C p, rfl⟩
  · intro C
    refine ⟨fun _ _ => rfl, fun {p q} u => by cases u; rfl, ?_,
      OMA.P_mo_295062.phi2_essSurj_of_split C⟩
    intro A D
    exact ⟨fun _ => rfl,
      OMA.P_mo_295062.shearIso_zero C A D,
      OMA.P_mo_295062.shearIso_add C A D,
      OMA.P_mo_295062.autS2_unique_factorization C A D⟩
  · exact ⟨OMA.P_mo_295062.f2VecCat_allExactSplit,
      OMA.P_mo_295062.f2VecCat_k0_nonDegenerate,
      OMA.P_mo_295062.compK0_bijective_of_split OMA.S_mo_295062.f2VecCat
        OMA.P_mo_295062.f2VecCat_allExactSplit,
      OMA.P_mo_295062.f2VecCat_nontrivial_shear⟩
  · exact ⟨OMA.P_mo_295062.z4ModCat_not_allExactSplit,
      OMA.P_mo_295062.z4ModCat_k0Mon_neq,
      OMA.P_mo_295062.z4ModCat_compK0_eq⟩

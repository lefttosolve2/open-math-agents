import OMAStatements.S_mo_474769
import Mathlib

-- Problem: mo-474769
-- Upstream: https://mathoverflow.net/questions/474769
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_474769
open OMA.S_mo_474769

private theorem zext {n : ℕ} {x y : Z2Cocycle n}
    (h : ∀ i j k, x.val i j k = y.val i j k) : x = y := by
  cases x; cases y
  congr
  funext i j k
  exact h i j k

def zz (n : ℕ) : Z2Cocycle n where
  val := fun _ _ _ => false
  norm := by intros; rfl
  cocycle := by intros; rfl

theorem zero_iff {n : ℕ} (z : Z2Cocycle n) : z.isZero ↔ z = zz n := by
  constructor
  · exact fun h => zext h
  · rintro rfl
    intro i j k
    rfl

theorem least_unique {c : Nat.Partrec.Code} {s t : ℕ}
    (hs : IsLeastHalt c s) (ht : IsLeastHalt c t) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · have := ht.2 s h
    rw [hs.1] at this
    contradiction
  · exact h
  · have := hs.2 t h
    rw [ht.1] at this
    contradiction

def repr {c : Nat.Partrec.Code} {n : ℕ} : HaltSimplex c n → Z2Cocycle n
  | .trivial => zz n
  | .nontrivial _ _ z _ => z

theorem repr_inj (c : Nat.Partrec.Code) (n : ℕ) :
    Function.Injective (@repr c n) := by
  intro x y h
  cases x with
  | trivial =>
    cases y with
    | trivial => rfl
    | nontrivial t ht z hz =>
      exact False.elim (hz ((zero_iff z).2 h.symm))
  | nontrivial t ht z hz =>
    cases y with
    | trivial => exact False.elim (hz ((zero_iff z).2 h))
    | nontrivial s hs w hw =>
      have e := least_unique ht hs
      subst s
      change z = w at h
      subst w
      rfl

def pack {c : Nat.Partrec.Code} {n : ℕ} (t : ℕ) (ht : IsLeastHalt c t)
    (z : Z2Cocycle n) : HaltSimplex c n :=
  if h : z.isZero then .trivial else .nontrivial t ht z h

theorem repr_pack {c : Nat.Partrec.Code} {n : ℕ} (t : ℕ) (ht : IsLeastHalt c t)
    (z : Z2Cocycle n) : repr (pack t ht z) = z := by
  unfold pack
  split
  · exact ((zero_iff z).1 ‹_›).symm
  · rfl

theorem repr_face {c : Nat.Partrec.Code} {n : ℕ} (i : Fin (n+2))
    (x : HaltSimplex c (n+1)) :
    repr (haltFace c n i x) = (repr x).face i := by
  cases x with
  | trivial => exact zext (fun _ _ _ => rfl)
  | nontrivial t ht z hz => exact repr_pack t ht (z.face i)

theorem repr_degen {c : Nat.Partrec.Code} {n : ℕ} (i : Fin (n+1))
    (x : HaltSimplex c n) :
    repr (haltDegen c n i x) = (repr x).degen i := by
  cases x with
  | trivial => exact zext (fun _ _ _ => rfl)
  | nontrivial t ht z hz => exact repr_pack t ht (z.degen i)

theorem ff (n : ℕ) (i j : Fin (n+2)) (h : i ≤ j) (a : Fin (n+1)) :
    j.succ.succAbove (i.succAbove a) = i.castSucc.succAbove (j.succAbove a) := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ,
    apply_ite Fin.val] at *
  split_ifs <;> omega

theorem dd (n : ℕ) (i j : Fin (n+1)) (h : i ≤ j) (a : Fin (n+3)) :
    i.predAbove (j.succ.predAbove a) = j.predAbove (i.castSucc.predAbove a) := by
  apply Fin.ext
  simp only [Fin.predAbove, Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ,
    apply_dite Fin.val, Fin.val_pred, Fin.coe_castPred, dite_eq_ite] at *
  split_ifs <;> omega

theorem fdlt (n : ℕ) (i j : Fin (n+2)) (h : i < j) (a : Fin (n+2)) :
    j.predAbove (i.castSucc.succAbove a) =
      (⟨i.val, by omega⟩ : Fin (n+2)).succAbove ((⟨j.val-1, by omega⟩ : Fin (n+1)).predAbove a) := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ,
    apply_ite Fin.val, apply_dite Fin.val, Fin.val_pred, Fin.coe_castPred, dite_eq_ite] at *
  split_ifs <;> omega

theorem fdgt (n : ℕ) (i : Fin (n+3)) (j : Fin (n+2)) (h : j.val+1 < i.val) (a : Fin (n+2)) :
    j.predAbove (i.succAbove a) =
      (⟨i.val-1, by omega⟩ : Fin (n+2)).succAbove ((⟨j.val, by omega⟩ : Fin (n+1)).predAbove a) := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ,
    apply_ite Fin.val, apply_dite Fin.val, Fin.val_pred, Fin.coe_castPred, dite_eq_ite] at *
  split_ifs <;> omega

theorem fdr (n : ℕ) (j : Fin (n+1)) (a : Fin (n+1)) :
    j.predAbove (j.succ.succAbove a) = a := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ,
    apply_ite Fin.val, apply_dite Fin.val, Fin.val_pred, Fin.coe_castPred, dite_eq_ite]
  split_ifs <;> omega

abbrev Q (c : Nat.Partrec.Code) : S_mo_474769.SSet where
  obj := HaltSimplex c
  face := haltFace c
  degen := haltDegen c
  face_face n i j x h := by
    apply repr_inj
    simp only [repr_face]
    apply zext
    intro a b d
    simp only [Z2Cocycle.face, ff n i j h]
  degen_degen n i j x h := by
    apply repr_inj
    simp only [repr_degen]
    apply zext
    intro a b d
    simp only [Z2Cocycle.degen, dd n i j h]
  face_degen_lt n i j x h := by
    apply repr_inj
    simp only [repr_face, repr_degen]
    apply zext
    intro a b d
    simp only [Z2Cocycle.face, Z2Cocycle.degen, fdlt n i j h]
  face_degen_eq_left n j x := by
    apply repr_inj
    simp only [repr_face, repr_degen]
    apply zext
    intro a b d
    simp only [Z2Cocycle.face, Z2Cocycle.degen, Fin.predAbove_succAbove]
  face_degen_eq_right n j x := by
    apply repr_inj
    simp only [repr_face, repr_degen]
    apply zext
    intro a b d
    simp only [Z2Cocycle.face, Z2Cocycle.degen, fdr]
  face_degen_gt n i j x h := by
    apply repr_inj
    simp only [repr_face, repr_degen]
    apply zext
    intro a b d
    simp only [Z2Cocycle.face, Z2Cocycle.degen, fdgt n i j h]


abbrev ZQ : S_mo_474769.SSet where
  obj := Z2Cocycle
  face _ := Z2Cocycle.face
  degen _ := Z2Cocycle.degen
  face_face n i j x h := by
    apply zext
    intro a b d
    simp only [Z2Cocycle.face, ff n i j h]
  degen_degen n i j x h := by
    apply zext
    intro a b d
    simp only [Z2Cocycle.degen, dd n i j h]
  face_degen_lt n i j x h := by
    apply zext
    intro a b d
    simp only [Z2Cocycle.face, Z2Cocycle.degen, fdlt n i j h]
  face_degen_eq_left n j x := by
    apply zext
    intro a b d
    simp only [Z2Cocycle.face, Z2Cocycle.degen, Fin.predAbove_succAbove]
  face_degen_eq_right n j x := by
    apply zext
    intro a b d
    simp only [Z2Cocycle.face, Z2Cocycle.degen, fdr]
  face_degen_gt n i j x h := by
    apply zext
    intro a b d
    simp only [Z2Cocycle.face, Z2Cocycle.degen, fdgt n i j h]

def addz {n : ℕ} (x y : Z2Cocycle n) : Z2Cocycle n where
  val a b d := xor (x.val a b d) (y.val a b d)
  norm a b d h := by rw [x.norm _ _ _ h, y.norm _ _ _ h]; rfl
  cocycle a b d e h1 h2 h3 := by
    have hx := x.cocycle a b d e h1 h2 h3
    have hy := y.cocycle a b d e h1 h2 h3
    generalize x.val b d e = p at *
    generalize x.val a d e = q at *
    generalize x.val a b e = r at *
    generalize x.val a b d = s at *
    generalize y.val b d e = t at *
    generalize y.val a d e = u at *
    generalize y.val a b e = v at *
    generalize y.val a b d = w at *
    decide +revert

theorem addz_face {n : ℕ} (i : Fin (n+2)) (x y : Z2Cocycle (n+1)) :
    (addz x y).face i = addz (x.face i) (y.face i) := by
  apply zext
  intros
  rfl

theorem addz_self {n : ℕ} (x : Z2Cocycle n) : addz x x = zz n := by
  apply zext
  intro a b d
  change xor (x.val a b d) (x.val a b d) = false
  cases x.val a b d <;> rfl

theorem addz_zero {n : ℕ} (x : Z2Cocycle n) : addz x (zz n) = x := by
  apply zext
  intro a b d
  change xor (x.val a b d) false = x.val a b d
  cases x.val a b d <;> rfl

theorem addz_cancel {n : ℕ} (x y : Z2Cocycle n) : addz x (addz y x) = y := by
  apply zext
  intro a b d
  change xor (x.val a b d) (xor (y.val a b d) (x.val a b d)) = y.val a b d
  cases x.val a b d <;> cases y.val a b d <;> rfl

theorem degen_zz {n : ℕ} (i : Fin (n+1)) : (zz n).degen i = zz (n+1) :=
  zext (fun _ _ _ => rfl)

theorem horn_fill (n : ℕ) (k : Fin (n+3))
    (h : ∀ j : Fin (n+3), j ≠ k → Z2Cocycle (n+1))
    (hc : IsCompatibleHorn ZQ n k h) :
    ∃ x : Z2Cocycle (n+2), ∀ j hj, x.face j = h j hj := by
  classical
  have compat (i j : Fin (n+3)) (hi : i ≠ k) (hj : j ≠ k) (hlt : i < j) :
      (h j hj).face ⟨i.val, by omega⟩ =
        (h i hi).face ⟨j.val-1, by omega⟩ := by
    let a : Fin (n+2) := ⟨i.val, by omega⟩
    let b : Fin (n+2) := ⟨j.val-1, by omega⟩
    have ea : a.castSucc = i := Fin.ext rfl
    have eb : b.succ = j := by apply Fin.ext; simp [b]; omega
    have hab : a ≤ b := by simp [a,b,Fin.le_def]; omega
    have e := hc a b (ea ▸ hi) (eb ▸ hj) hab
    change (h b.succ _).face a = (h a.castSucc _).face b at e
    simpa only [ea, eb] using e
  have faceface (i j : Fin (n+3)) (hlt : i < j) (x : Z2Cocycle (n+2)) :
      (x.face j).face ⟨i.val, by omega⟩ =
        (x.face i).face ⟨j.val-1, by omega⟩ := by
    let a : Fin (n+2) := ⟨i.val, by omega⟩
    let b : Fin (n+2) := ⟨j.val-1, by omega⟩
    have ea : a.castSucc = i := Fin.ext rfl
    have eb : b.succ = j := by apply Fin.ext; simp [b]; omega
    have hab : a ≤ b := by simp [a,b,Fin.le_def]; omega
    have e := ZQ.face_face n a b x hab
    change (x.face b.succ).face a = (x.face a.castSucc).face b at e
    simpa only [ea, eb] using e
  have fdleft (i : Fin (n+3)) (j : Fin (n+2)) (hlt : i.val < j.val)
      (x : Z2Cocycle (n+1)) :
      (x.degen j).face i =
        (x.face ⟨i.val, by omega⟩).degen ⟨j.val-1, by omega⟩ := by
    let a : Fin (n+2) := ⟨i.val, by omega⟩
    have ea : a.castSucc = i := Fin.ext rfl
    have ha : a < j := hlt
    have e := ZQ.face_degen_lt n a j x ha
    change (x.degen j).face a.castSucc = (x.face ⟨a.val, _⟩).degen ⟨j.val-1, _⟩ at e
    simpa only [ea, a] using e
  have fdright (i : Fin (n+3)) (j : Fin (n+2)) (hlt : j.val+1 < i.val)
      (x : Z2Cocycle (n+1)) :
      (x.degen j).face i =
        (x.face ⟨i.val-1, by omega⟩).degen ⟨j.val, by omega⟩ :=
    ZQ.face_degen_gt n i j x hlt
  have low (m : ℕ) (hm : m ≤ k.val) :
      ∃ x : Z2Cocycle (n+2), ∀ (j : Fin (n+3)) (hj : j ≠ k),
        j.val < m → x.face j = h j hj := by
    induction m with
    | zero => exact ⟨zz _, fun j hj hjm => False.elim (by omega)⟩
    | succ m ih =>
      obtain ⟨x, hx⟩ := ih (by omega)
      let i : Fin (n+3) := ⟨m, by omega⟩
      let s : Fin (n+2) := ⟨m, by omega⟩
      have hi : i ≠ k := by intro e; have := congrArg Fin.val e; simp [i] at this; omega
      have es : s.castSucc = i := Fin.ext rfl
      let d := addz (h i hi) (x.face i)
      refine ⟨addz x (d.degen s), ?_⟩
      intro j hj hjm
      rw [addz_face]
      by_cases eji : j = i
      · subst j
        have e : (d.degen s).face s.castSucc = d := ZQ.face_degen_eq_left (n+1) s d
        rw [es] at e
        rw [e]
        exact addz_cancel _ _
      · have hjlt : j.val < m := by
          have : j.val ≠ i.val := fun e => eji (Fin.ext e)
          dsimp [i] at this
          omega
        have hji : j < i := hjlt
        have delta : d.face ⟨j.val, by omega⟩ = zz n := by
          dsimp [d]
          rw [addz_face, compat j i hj hi hji, faceface j i hji x, hx j hj hjlt, addz_self]
        rw [fdleft j s (show j.val < s.val from hjlt), delta, degen_zz, addz_zero]
        exact hx j hj hjlt
  obtain ⟨x, hx⟩ := low k.val le_rfl
  have high (m : ℕ) (hm : m ≤ n+2-k.val) :
      ∃ x : Z2Cocycle (n+2), ∀ (j : Fin (n+3)) (hj : j ≠ k),
        j.val < k.val ∨ n+2-m < j.val → x.face j = h j hj := by
    induction m with
    | zero =>
      refine ⟨x, ?_⟩
      intro j hj hjm
      exact hx j hj (by omega)
    | succ m ih =>
      obtain ⟨y, hy⟩ := ih (by omega)
      let i : Fin (n+3) := ⟨n+2-m, by omega⟩
      let s : Fin (n+2) := ⟨n+2-m-1, by omega⟩
      have hi : i ≠ k := by intro e; have := congrArg Fin.val e; simp [i] at this; omega
      have es : s.succ = i := by apply Fin.ext; simp [s,i]; omega
      let d := addz (h i hi) (y.face i)
      refine ⟨addz y (d.degen s), ?_⟩
      intro j hj hjm
      rw [addz_face]
      by_cases eji : j = i
      · subst j
        have e : (d.degen s).face s.succ = d := ZQ.face_degen_eq_right (n+1) s d
        rw [es] at e
        rw [e]
        exact addz_cancel _ _
      · have hj' : j.val < k.val ∨ i.val < j.val := by
          have : j.val ≠ i.val := fun e => eji (Fin.ext e)
          dsimp [i] at *
          omega
        rcases hj' with hjlow | hjhigh
        · have hji : j < i := by change j.val < n+2-m; omega
          have delta : d.face ⟨j.val, by omega⟩ = zz n := by
            dsimp [d]
            rw [addz_face, compat j i hj hi hji, faceface j i hji y, hy j hj (Or.inl hjlow), addz_self]
          rw [fdleft j s (by dsimp [s]; omega), delta, degen_zz, addz_zero]
          exact hy j hj (Or.inl hjlow)
        · have hij : i < j := hjhigh
          have delta : d.face ⟨j.val-1, by omega⟩ = zz n := by
            dsimp [d]
            rw [addz_face, ← compat i j hi hj hij, ← faceface i j hij y,
              hy j hj (Or.inr hjhigh), addz_self]
          rw [fdright j s (by change n+2-m-1+1 < j.val; change n+2-m < j.val at hjhigh; omega), delta, degen_zz, addz_zero]
          exact hy j hj (Or.inr hjhigh)
  obtain ⟨y, hy⟩ := high (n+2-k.val) le_rfl
  refine ⟨y, ?_⟩
  intro j hj
  apply hy j hj
  have hne : j.val ≠ k.val := fun e => hj (Fin.ext e)
  omega


theorem least_dom {c : Nat.Partrec.Code} {t : ℕ} (ht : IsLeastHalt c t) :
    (c.eval 0).Dom := by
  apply Part.dom_iff_mem.mpr
  have ht' := ht.1
  cases e : Nat.Partrec.Code.evaln t c 0 with
  | none => simp [e] at ht'
  | some a =>
    exact ⟨a, Nat.Partrec.Code.evaln_sound (k := t) (by simp [e])⟩

theorem exists_least {c : Nat.Partrec.Code} (hc : (c.eval 0).Dom) :
    ∃ t, IsLeastHalt c t := by
  obtain ⟨a, ha⟩ := Part.dom_iff_mem.mp hc
  obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp ha
  have hex : ∃ t, (Nat.Partrec.Code.evaln t c 0).isSome = true := by
    refine ⟨t, ?_⟩
    cases e : Nat.Partrec.Code.evaln t c 0 <;> simp_all
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro s hs
  have hn := Nat.find_min hex hs
  cases e : Nat.Partrec.Code.evaln s c 0 <;> simp_all

theorem all_triv {c : Nat.Partrec.Code} (hc : ¬ (c.eval 0).Dom)
    {n : ℕ} (x : HaltSimplex c n) : x = .trivial := by
  cases x with
  | trivial => rfl
  | nontrivial t ht z hz => exact (hc (least_dom ht)).elim

theorem small {n : ℕ} (hn : n < 2) (z : Z2Cocycle n) : z.isZero := by
  intro i j k
  apply z.norm
  intro h
  have h1 : i.val < j.val := h.1
  have h2 : j.val < k.val := h.2
  omega

theorem small_triv {c : Nat.Partrec.Code} {n : ℕ} (hn : n < 2)
    (x : HaltSimplex c n) : x = .trivial := by
  cases x with
  | trivial => rfl
  | nontrivial t ht z hz => exact (hz (small hn z)).elim

theorem kan (c : Nat.Partrec.Code) : IsKanComplex (Q c) := by
  intro n k h hh
  by_cases hc : (c.eval 0).Dom
  · obtain ⟨t, ht⟩ := exists_least hc
    let h' : ∀ j : Fin (n+3), j ≠ k → Z2Cocycle (n+1) := fun j hj => repr (h j hj)
    have hh' : IsCompatibleHorn ZQ n k h' := by
      intro i j hi hj hij
      have e := congrArg repr (hh i j hi hj hij)
      change repr (haltFace c n i (h j.succ hj)) =
        repr (haltFace c n j (h i.castSucc hi)) at e
      simpa only [repr_face] using e
    obtain ⟨z, hz⟩ := horn_fill n k h' hh'
    refine ⟨pack t ht z, ?_⟩
    intro j hj
    apply repr_inj
    change repr (haltFace c (n+1) j (pack t ht z)) = repr (h j hj)
    rw [repr_face, repr_pack]
    exact hz j hj
  · refine ⟨HaltSimplex.trivial, ?_⟩
    intro j hj
    exact (all_triv hc (h j hj)).symm

def triangle : Z2Cocycle 2 where
  val i j k := decide (i < j ∧ j < k)
  norm i j k h := by simp [h]
  cocycle i j k l h1 h2 h3 := by
    have h1' : i.val < j.val := h1
    have h2' : j.val < k.val := h2
    have h3' : k.val < l.val := h3
    omega

theorem triangle_nz : ¬ triangle.isZero := by
  intro h
  have hh := h 0 1 2
  have e : triangle.val 0 1 2 = true := by decide
  rw [e] at hh
  contradiction

theorem strict_iff (c : Nat.Partrec.Code) :
    IsStrict1Category (Q c) ↔ ¬ (c.eval 0).Dom := by
  constructor
  · intro hs hc
    obtain ⟨t, ht⟩ := exists_least hc
    let horn : ∀ j : Fin 3, j ≠ 1 → HaltSimplex c 1 := fun _ _ => .trivial
    have hh : IsCompatibleHorn (Q c) 0 1 horn := by intro i j hi hj hij; rfl
    obtain ⟨x, hx, hu⟩ := hs 0 1 (by decide) (by decide) horn hh
    have h1 := hu (HaltSimplex.trivial : HaltSimplex c 2) (by intro j hj; rfl)
    have h2 := hu (.nontrivial t ht triangle triangle_nz) (by
      intro j hj
      apply small_triv
      decide)
    have e : (HaltSimplex.trivial : HaltSimplex c 2) = .nontrivial t ht triangle triangle_nz := h1.trans h2.symm
    cases e
  · intro hc n k hk1 hk2 horn hh
    refine ⟨HaltSimplex.trivial, ?_, ?_⟩
    · intro j hj
      exact (all_triv hc (horn j hj)).symm
    · intro y hy
      exact all_triv hc y

theorem discrete_iff (c : Nat.Partrec.Code) :
    HasDiscreteHomSpaces (Q c) ↔ ¬ (c.eval 0).Dom := by
  constructor
  · intro hd hc
    obtain ⟨t, ht⟩ := exists_least hc
    let f : HaltSimplex c 1 := .trivial
    let a : HaltSimplex c 2 := .nontrivial t ht triangle triangle_nz
    have ha (j : Fin 3) : (Q c).face 1 j a = f := small_triv (by decide) _
    obtain ⟨g, h0, h1, h2, h3⟩ := hd f a (ha 0) (ha 1) (ha 2)
    let z : Z2Cocycle 3 := repr g
    have e0 : z.face 0 = zz 2 := by
      have e := congrArg repr h0
      change repr (haltFace c 2 0 g) = zz 2 at e
      rw [repr_face] at e
      exact e
    have e1 : z.face 1 = zz 2 := by
      have e := congrArg repr h1
      change repr (haltFace c 2 1 g) = zz 2 at e
      rw [repr_face] at e
      exact e
    have e2 : z.face 2 = triangle := by
      have e := congrArg repr h2
      change repr (haltFace c 2 2 g) = triangle at e
      rw [repr_face] at e
      exact e
    have e3 : z.face 3 = zz 2 := by
      have e := congrArg repr h3
      change repr (haltFace c 2 3 g) = zz 2 at e
      rw [repr_face] at e
      exact e
    have v0 : z.val 1 2 3 = false := congrArg (fun w : Z2Cocycle 2 => w.val 0 1 2) e0
    have v1 : z.val 0 2 3 = false := congrArg (fun w : Z2Cocycle 2 => w.val 0 1 2) e1
    have v2 : z.val 0 1 3 = true := congrArg (fun w : Z2Cocycle 2 => w.val 0 1 2) e2
    have v3 : z.val 0 1 2 = false := congrArg (fun w : Z2Cocycle 2 => w.val 0 1 2) e3
    have coc := z.cocycle 0 1 2 3 (by decide) (by decide) (by decide)
    rw [v0, v1, v2, v3] at coc
    contradiction
  · intro hc f a h0 h1 h2
    refine ⟨HaltSimplex.trivial, ?_, ?_, ?_, ?_⟩ <;> symm <;> exact all_triv hc _

theorem diverge : ¬ (divergingCode.eval 0).Dom := by
  simp [divergingCode, Nat.Partrec.Code.eval, Nat.unpaired]
  let p : ℕ →. Bool := fun _ => Part.map (fun m : ℕ => decide (m = 0))
    ((Part.some 0).bind fun x => Part.some (Nat.succ x))
  change ¬ (Nat.rfind p).Dom
  intro hp
  obtain ⟨n, hn, _⟩ := Nat.rfind_dom.mp hp
  change true ∈ Part.map (fun m : ℕ => decide (m = 0))
    ((Part.some 0).bind fun x => Part.some (Nat.succ x)) at hn
  simp at hn

theorem zero_halts : (Nat.Partrec.Code.zero.eval 0).Dom := by
  trivial

end OMA.Aux_mo_474769

open OMA.S_mo_474769 OMA.Aux_mo_474769 in
theorem OMA.solution : type_of% @OMA.S_mo_474769.main := by
  refine ⟨Q, fun _ => ⟨rfl, HEq.rfl, HEq.rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    exact ⟨kan c, fun n k _ _ => kan c n k⟩
  · intro c
    exact ⟨strict_iff c, discrete_iff c⟩
  · constructor
    · intro h
      exact ComputablePred.halting_problem 0 (h.not.of_eq (fun c => by
        rw [strict_iff c]
        simp))
    · intro h
      exact ComputablePred.halting_problem 0 (h.not.of_eq (fun c => by
        rw [discrete_iff c]
        simp))
  · exact ⟨fun h => (strict_iff _).mp h zero_halts,
      fun h => (discrete_iff _).mp h zero_halts⟩
  · exact ⟨(strict_iff _).mpr diverge, (discrete_iff _).mpr diverge⟩

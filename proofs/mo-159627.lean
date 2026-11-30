import OMAStatements.S_mo_159627

open SimpleGraph OMA.S_mo_159627

namespace MO159627Disproof

-- Two edge-disjoint copies of K_{3,3} on Fin 10 sharing only {0, 1}:
-- H1 = {0, 1, 2} x {3, 4, 5}, H2 = {0, 1, 6} x {7, 8, 9}
def isH1Edge (u v : Fin 10) : Bool :=
  ((u.val ≤ 2) && (3 ≤ v.val && v.val ≤ 5)) ||
  ((v.val ≤ 2) && (3 ≤ u.val && u.val ≤ 5))

def isH2Edge (u v : Fin 10) : Bool :=
  (((u.val ≤ 1) || (u.val == 6)) && (7 ≤ v.val && v.val ≤ 9)) ||
  (((v.val ≤ 1) || (v.val == 6)) && (7 ≤ u.val && u.val ≤ 9))

def isGEdge (u v : Fin 10) : Bool :=
  isH1Edge u v || isH2Edge u v

lemma isGEdge_symm (u v : Fin 10) : isGEdge u v = isGEdge v u := by
  revert u v; decide

lemma isGEdge_irrefl (u : Fin 10) : isGEdge u u = false := by
  revert u; decide

abbrev G : SimpleGraph (Fin 10) where
  Adj u v := isGEdge u v = true
  symm := ⟨fun u v h => by rw [isGEdge_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [isGEdge_irrefl] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (isGEdge u v = true))

lemma isH1Edge_symm (u v : Fin 10) : isH1Edge u v = isH1Edge v u := by revert u v; decide
lemma isH1Edge_vert (u v : Fin 10) : isH1Edge u v = true → u.val ≤ 5 := by revert u v; decide
lemma isH2Edge_symm (u v : Fin 10) : isH2Edge u v = isH2Edge v u := by revert u v; decide
lemma isH2Edge_vert (u v : Fin 10) : isH2Edge u v = true → u.val ≤ 1 ∨ 6 ≤ u.val := by revert u v; decide

abbrev H1 : G.Subgraph where
  verts := {v : Fin 10 | v.val ≤ 5}
  Adj u v := isH1Edge u v = true
  adj_sub {u v} h := by simp [G, isGEdge, h]
  edge_vert {u v} h := isH1Edge_vert u v h
  symm := ⟨fun u v h => by rw [isH1Edge_symm]; exact h⟩

abbrev H2 : G.Subgraph where
  verts := {v : Fin 10 | v.val ≤ 1 ∨ 6 ≤ v.val}
  Adj u v := isH2Edge u v = true
  adj_sub {u v} h := by simp [G, isGEdge, h]
  edge_vert {u v} h := isH2Edge_vert u v h
  symm := ⟨fun u v h => by rw [isH2Edge_symm]; exact h⟩

def Hfam : Fin 2 → G.Subgraph
  | ⟨0, _⟩ => H1
  | ⟨1, _⟩ => H2

-- Explicit torus rotation system on G (V = 10, E = 18, F = 8, c = 1 => g = 1)
-- rot = {0: [3, 8, 9, 5, 7, 4], 1: [3, 5, 9, 4, 7, 8], 2: [3, 4, 5],
--        3: [0, 2, 1], 4: [0, 1, 2], 5: [0, 1, 2],
--        6: [7, 9, 8], 7: [0, 6, 1], 8: [0, 1, 6], 9: [0, 6, 1]}
def rotNext (u v : Fin 10) : Fin 10 :=
  match u.val, v.val with
  | 0, 3 => 8 | 0, 8 => 9 | 0, 9 => 5 | 0, 5 => 7 | 0, 7 => 4 | 0, 4 => 3
  | 1, 3 => 5 | 1, 5 => 9 | 1, 9 => 4 | 1, 4 => 7 | 1, 7 => 8 | 1, 8 => 3
  | 2, 3 => 4 | 2, 4 => 5 | 2, 5 => 3
  | 3, 0 => 2 | 3, 2 => 1 | 3, 1 => 0
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 0
  | 5, 0 => 1 | 5, 1 => 2 | 5, 2 => 0
  | 6, 7 => 9 | 6, 9 => 8 | 6, 8 => 7
  | 7, 0 => 6 | 7, 6 => 1 | 7, 1 => 0
  | 8, 0 => 1 | 8, 1 => 6 | 8, 6 => 0
  | 9, 0 => 6 | 9, 6 => 1 | 9, 1 => 0
  | _, _ => v

def rotPrev (u v : Fin 10) : Fin 10 :=
  match u.val, v.val with
  | 0, 8 => 3 | 0, 9 => 8 | 0, 5 => 9 | 0, 7 => 5 | 0, 4 => 7 | 0, 3 => 4
  | 1, 5 => 3 | 1, 9 => 5 | 1, 4 => 9 | 1, 7 => 4 | 1, 8 => 7 | 1, 3 => 8
  | 2, 4 => 3 | 2, 5 => 4 | 2, 3 => 5
  | 3, 2 => 0 | 3, 1 => 2 | 3, 0 => 1
  | 4, 1 => 0 | 4, 2 => 1 | 4, 0 => 2
  | 5, 1 => 0 | 5, 2 => 1 | 5, 0 => 2
  | 6, 9 => 7 | 6, 8 => 9 | 6, 7 => 8
  | 7, 6 => 0 | 7, 1 => 6 | 7, 0 => 1
  | 8, 1 => 0 | 8, 6 => 1 | 8, 0 => 6
  | 9, 6 => 0 | 9, 1 => 6 | 9, 0 => 1
  | _, _ => v

lemma rotNext_adj (u v : Fin 10) (h : G.Adj u v) : G.Adj u (rotNext u v) := by
  change isGEdge u v = true at h
  change isGEdge u (rotNext u v) = true
  revert u v h; decide

lemma rotPrev_adj (u v : Fin 10) (h : G.Adj u v) : G.Adj u (rotPrev u v) := by
  change isGEdge u v = true at h
  change isGEdge u (rotPrev u v) = true
  revert u v h; decide

lemma rotPrev_rotNext (u v : Fin 10) (h : G.Adj u v) : rotPrev u (rotNext u v) = v := by
  change isGEdge u v = true at h
  revert u v h; decide

lemma rotNext_rotPrev (u v : Fin 10) (h : G.Adj u v) : rotNext u (rotPrev u v) = v := by
  change isGEdge u v = true at h
  revert u v h; decide

def σG : Equiv.Perm G.Dart where
  toFun d := ⟨(d.fst, rotNext d.fst d.snd), rotNext_adj d.fst d.snd d.adj⟩
  invFun d := ⟨(d.fst, rotPrev d.fst d.snd), rotPrev_adj d.fst d.snd d.adj⟩
  left_inv d := by
    cases d with | mk p hp =>
    rcases p with ⟨u, v⟩
    apply Dart.ext; apply Prod.ext <;> simp [rotPrev_rotNext u v hp]
  right_inv d := by
    cases d with | mk p hp =>
    rcases p with ⟨u, v⟩
    apply Dart.ext; apply Prod.ext <;> simp [rotNext_rotPrev u v hp]

lemma perm_mul_zpow_pred {α : Type*} (φ : Equiv.Perm α) (n : ℕ) :
    φ * φ ^ (-(n : ℤ) - 1) = φ ^ (-(n : ℤ)) := by
  rw [← zpow_one_add]; congr 1; omega

lemma σG_isRotation : IsRotation G σG := by
  intro d1 d2
  constructor
  · rintro ⟨k, hk⟩
    have hfst : ∀ (z : ℤ) (d : G.Dart), ((σG ^ z) d).fst = d.fst := by
      intro z
      induction z using Int.induction_on with
      | zero => intro d; rfl
      | succ n ih =>
        intro d
        rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply]
        exact ih d
      | pred n ih =>
        intro d
        rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, Equiv.Perm.mul_apply, zpow_neg_one]
        exact ih d
    rw [← hk, hfst]
  · intro hfst
    -- Show by brute force over Fin 10 that some power k ∈ Fin 6 maps d1 to d2
    have hfin : ∀ (u v w : Fin 10), isGEdge u v = true → isGEdge u w = true →
        ∃ k : Fin 6, (Nat.iterate (rotNext u) k.val v) = w := by
      decide
    obtain ⟨k, hk⟩ := hfin d1.fst d1.snd d2.snd d1.adj (hfst ▸ d2.adj)
    refine ⟨(k.val : ℤ), ?_⟩
    have hpow : ∀ (n : ℕ) (d : G.Dart),
        ((σG ^ (n : ℤ)) d).fst = d.fst ∧ ((σG ^ (n : ℤ)) d).snd = Nat.iterate (rotNext d.fst) n d.snd := by
      intro n
      induction n with
      | zero => intro d; simp
      | succ n ih =>
        intro d
        rw [Nat.cast_succ, add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, Function.iterate_succ_apply']
        refine ⟨(ih d).1, ?_⟩
        change rotNext ((σG ^ (n : ℤ)) d).toProd.1 ((σG ^ (n : ℤ)) d).toProd.2 = _
        rw [(ih d).1, (ih d).2]
    apply Dart.ext; apply Prod.ext
    · rw [(hpow k.val d1).1, hfst]
    · rw [(hpow k.val d1).2, hk]

-- Compute the face ID (0..7) for each dart of G!
def faceStep (p : Fin 10 × Fin 10) : Fin 10 × Fin 10 :=
  (p.2, rotNext p.2 p.1)

def orbitMin (p : Fin 10 × Fin 10) : Fin 8 :=
  match p.1.val, p.2.val with
  | 0, 3 => 0 | 0, 4 => 5 | 0, 5 => 3 | 0, 7 => 4 | 0, 8 => 1 | 0, 9 => 2
  | 1, 3 => 1 | 1, 4 => 4 | 1, 5 => 6 | 1, 7 => 5 | 1, 8 => 7 | 1, 9 => 3
  | 2, 3 => 6 | 2, 4 => 0 | 2, 5 => 4 | 3, 0 => 1 | 3, 1 => 6 | 3, 2 => 0
  | 4, 0 => 0 | 4, 1 => 5 | 4, 2 => 4 | 5, 0 => 4 | 5, 1 => 3 | 5, 2 => 6
  | 6, 7 => 7 | 6, 8 => 2 | 6, 9 => 4 | 7, 0 => 5 | 7, 1 => 7 | 7, 6 => 4
  | 8, 0 => 2 | 8, 1 => 1 | 8, 6 => 7 | 9, 0 => 3 | 9, 1 => 4 | 9, 6 => 2
  | _, _ => 0

lemma orbitMin_step (u v : Fin 10) (h : G.Adj u v) :
    orbitMin (faceStep (u, v)) = orbitMin (u, v) := by
  change isGEdge u v = true at h; revert u v h; decide

lemma sameCycle_iff_orbitMin (d1 d2 : G.Dart) :
    (facePerm G σG).SameCycle d1 d2 ↔ orbitMin d1.toProd = orbitMin d2.toProd := by
  have hfp : ∀ d : G.Dart, ((facePerm G σG) d).toProd = faceStep d.toProd := fun d => rfl
  have hiter : ∀ (n : ℕ) (d : G.Dart),
      (((facePerm G σG) ^ (n : ℤ)) d).toProd = Nat.iterate faceStep n d.toProd := by
    intro n
    induction n with
    | zero => intro d; rfl
    | succ n ih =>
      intro d
      rw [Nat.cast_succ, add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, Function.iterate_succ_apply', hfp, ih]
  constructor
  · rintro ⟨z, hz⟩
    have hinv : ∀ (z : ℤ) (d : G.Dart),
        orbitMin (((facePerm G σG) ^ z) d).toProd = orbitMin d.toProd := by
      intro z
      induction z using Int.induction_on with
      | zero => intro d; simp
      | succ n ih =>
        intro d
        rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, hfp]
        have hadj := (((facePerm G σG) ^ (n : ℤ)) d).adj
        rw [orbitMin_step _ _ hadj, ih]
      | pred n ih =>
        intro d
        have hstep := orbitMin_step _ _ (((facePerm G σG) ^ (-(n : ℤ) - 1)) d).adj
        have hback : faceStep (((facePerm G σG) ^ (-(n : ℤ) - 1)) d).toProd =
            (((facePerm G σG) ^ (-(n : ℤ))) d).toProd := by
          rw [← hfp]
          have h1 : (facePerm G σG) (((facePerm G σG) ^ (-(n : ℤ) - 1)) d) =
              ((facePerm G σG) ^ (-(n : ℤ))) d := by
            rw [← Equiv.Perm.mul_apply, perm_mul_zpow_pred]
          exact congrArg SimpleGraph.Dart.toProd h1
        rw [← hstep, hback, ih]
    rw [← hz]
    exact (hinv z d1).symm
  · intro heq
    have hreach : ∀ (u1 v1 u2 v2 : Fin 10), isGEdge u1 v1 = true → isGEdge u2 v2 = true →
        orbitMin (u1, v1) = orbitMin (u2, v2) →
        ∃ k : Fin 12, Nat.iterate faceStep k.val (u1, v1) = (u2, v2) := by
      decide
    obtain ⟨k, hk⟩ := hreach d1.fst d1.snd d2.fst d2.snd d1.adj d2.adj heq
    refine ⟨(k.val : ℤ), ?_⟩
    apply Dart.ext
    rw [hiter k.val d1]
    exact hk

def faceRepG : Fin 8 → G.Dart
  | ⟨0, _⟩ => ⟨(0, 3), by decide⟩
  | ⟨1, _⟩ => ⟨(0, 8), by decide⟩
  | ⟨2, _⟩ => ⟨(0, 9), by decide⟩
  | ⟨3, _⟩ => ⟨(0, 5), by decide⟩
  | ⟨4, _⟩ => ⟨(0, 7), by decide⟩
  | ⟨5, _⟩ => ⟨(0, 4), by decide⟩
  | ⟨6, _⟩ => ⟨(1, 5), by decide⟩
  | ⟨7, _⟩ => ⟨(1, 8), by decide⟩

lemma numFaces_σG : numFaces G σG = 8 := by
  unfold numFaces
  have hno_iso : {v : Fin 10 | ∀ w : Fin 10, ¬ G.Adj v w} = ∅ := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall, Classical.not_not]
    have h : ∀ v : Fin 10, ∃ w : Fin 10, isGEdge v w = true := by decide
    exact h v
  rw [hno_iso, Set.ncard_empty, add_zero]
  have hrep : ∀ i : Fin 8, orbitMin (faceRepG i).toProd = i := by
    intro i; fin_cases i <;> rfl
  let eqv : Quotient (Equiv.Perm.SameCycle.setoid (facePerm G σG)) ≃ Fin 8 :=
    { toFun := Quotient.lift (fun d => orbitMin d.toProd)
        (fun d1 d2 h => (sameCycle_iff_orbitMin d1 d2).mp h)
      invFun := fun i => Quotient.mk _ (faceRepG i)
      left_inv := fun q => by
        induction q using Quotient.ind with | _ d =>
        apply Quotient.sound
        exact (sameCycle_iff_orbitMin (faceRepG (orbitMin d.toProd)) d).mpr (hrep (orbitMin d.toProd))
      right_inv := fun i => hrep i }
  rw [Nat.card_congr eqv, Nat.card_fin]

lemma G_connected : G.Connected := by
  refine ⟨fun u v => ?_⟩
  -- Every vertex reaches 0 in ≤ 2 steps!
  have hreach : ∀ x : Fin 10, G.Reachable x 0 := by
    intro x
    fin_cases x
    · exact Reachable.refl _
    · exact (Adj.reachable (by decide : isGEdge 1 3 = true)).trans (Adj.reachable (by decide : isGEdge 3 0 = true))
    · exact (Adj.reachable (by decide : isGEdge 2 3 = true)).trans (Adj.reachable (by decide : isGEdge 3 0 = true))
    · exact Adj.reachable (by decide : isGEdge 3 0 = true)
    · exact Adj.reachable (by decide : isGEdge 4 0 = true)
    · exact Adj.reachable (by decide : isGEdge 5 0 = true)
    · exact (Adj.reachable (by decide : isGEdge 6 7 = true)).trans (Adj.reachable (by decide : isGEdge 7 0 = true))
    · exact Adj.reachable (by decide : isGEdge 7 0 = true)
    · exact Adj.reachable (by decide : isGEdge 8 0 = true)
    · exact Adj.reachable (by decide : isGEdge 9 0 = true)
  exact (hreach u).trans (hreach v).symm

lemma G_edgeSet_ncard : G.edgeSet.ncard = 18 := by
  let isGE : Sym2 (Fin 10) → Bool := Sym2.lift ⟨isGEdge, isGEdge_symm⟩
  have heq : G.edgeSet = (Finset.univ.filter fun e : Sym2 (Fin 10) => isGE e = true : Finset (Sym2 (Fin 10))) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp [isGE, G]
  rw [heq, Set.ncard_coe_finset]
  decide

lemma genus_G_le_one : genus G ≤ 1 := by
  unfold genus
  refine Nat.sInf_le ⟨σG, σG_isRotation, ?_⟩
  have hV : Nat.card (Fin 10) = 10 := by simp
  have hC : Nat.card G.ConnectedComponent = 1 := by
    haveI : Unique G.ConnectedComponent :=
      { default := G.connectedComponentMk 0
        uniq := fun c => by
          induction c using ConnectedComponent.ind with | _ v =>
          exact ConnectedComponent.eq.mpr (G_connected v 0) }
    exact Nat.card_unique
  rw [hV, G_edgeSet_ncard, numFaces_σG, hC]
  norm_num

-- General invariance of genus under graph isomorphism
lemma genus_congr {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    genus G₁ = genus G₂ := by
  unfold genus
  congr 1
  ext g
  have hV : Nat.card V₁ = Nat.card V₂ := Nat.card_congr e.toEquiv
  have hE : G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
    let f : G₁.edgeSet ≃ G₂.edgeSet :=
      { toFun := fun x => ⟨Sym2.map e x.1, by
          rcases x with ⟨a, ha⟩
          induction a using Sym2.ind with | _ u v =>
          simpa [SimpleGraph.mem_edgeSet] using e.map_rel_iff.mpr ha⟩
        invFun := fun y => ⟨Sym2.map e.symm y.1, by
          rcases y with ⟨b, hb⟩
          induction b using Sym2.ind with | _ u v =>
          simpa [SimpleGraph.mem_edgeSet] using e.symm.map_rel_iff.mpr hb⟩
        left_inv := fun ⟨a, _⟩ => Subtype.ext (by induction a using Sym2.ind; simp)
        right_inv := fun ⟨b, _⟩ => Subtype.ext (by induction b using Sym2.ind; simp) }
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr f
  have hC : Nat.card G₁.ConnectedComponent = Nat.card G₂.ConnectedComponent := by
    let fc : G₁.ConnectedComponent ≃ G₂.ConnectedComponent :=
      { toFun := ConnectedComponent.map e.toHom
        invFun := ConnectedComponent.map e.symm.toHom
        left_inv := fun c => by
          induction c using ConnectedComponent.ind with | _ v =>
          simp [ConnectedComponent.map_mk]
        right_inv := fun c => by
          induction c using ConnectedComponent.ind with | _ v =>
          simp [ConnectedComponent.map_mk] }
    exact Nat.card_congr fc
  let eDart : G₁.Dart ≃ G₂.Dart :=
    { toFun := fun d => ⟨(e d.fst, e d.snd), e.map_rel_iff.mpr d.adj⟩
      invFun := fun d => ⟨(e.symm d.fst, e.symm d.snd), e.symm.map_rel_iff.mpr d.adj⟩
      left_inv := fun ⟨⟨u, v⟩, _⟩ => by apply Dart.ext; apply Prod.ext <;> simp
      right_inv := fun ⟨⟨u, v⟩, _⟩ => by apply Dart.ext; apply Prod.ext <;> simp }
  have h_iso : {v : V₁ | ∀ w : V₁, ¬ G₁.Adj v w}.ncard = {v : V₂ | ∀ w : V₂, ¬ G₂.Adj v w}.ncard := by
    let fiso : {v : V₁ | ∀ w : V₁, ¬ G₁.Adj v w} ≃ {v : V₂ | ∀ w : V₂, ¬ G₂.Adj v w} :=
      { toFun := fun ⟨v, hv⟩ => ⟨e v, fun w hw => hv (e.symm w) (by
          have := e.symm.map_rel_iff.mpr hw; simpa using this)⟩
        invFun := fun ⟨v, hv⟩ => ⟨e.symm v, fun w hw => hv (e w) (by
          have := e.map_rel_iff.mpr hw; simpa using this)⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (by simp)
        right_inv := fun ⟨v, _⟩ => Subtype.ext (by simp) }
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr fiso
  have hconj : ∀ (σ : Equiv.Perm G₁.Dart),
      let σ₂ : Equiv.Perm G₂.Dart := eDart.permCongr σ
      (IsRotation G₁ σ ↔ IsRotation G₂ σ₂) ∧ numFaces G₁ σ = numFaces G₂ σ₂ := by
    intro σ
    set σ₂ : Equiv.Perm G₂.Dart := eDart.permCongr σ
    have hpow : ∀ (z : ℤ) (d : G₁.Dart), (σ₂ ^ z) (eDart d) = eDart ((σ ^ z) d) := by
      intro z d
      have h1 : σ₂ ^ z = eDart.permCongr (σ ^ z) := by
        simpa [σ₂] using (map_zpow (Equiv.permCongrHom eDart) σ z).symm
      rw [h1]
      simp [Equiv.permCongr_apply]
    constructor
    · constructor
      · intro hrot d1 d2
        have h1 : σ₂.SameCycle d1 d2 ↔ σ.SameCycle (eDart.symm d1) (eDart.symm d2) := by
          constructor
          · rintro ⟨z, hz⟩
            refine ⟨z, ?_⟩
            apply eDart.injective
            rw [← hpow, eDart.apply_symm_apply, hz, eDart.apply_symm_apply]
          · rintro ⟨z, hz⟩
            refine ⟨z, ?_⟩
            have := hpow z (eDart.symm d1)
            rw [eDart.apply_symm_apply, hz, eDart.apply_symm_apply] at this
            exact this
        rw [h1, hrot]
        simp [eDart]
      · intro hrot d1 d2
        have h1 : σ.SameCycle d1 d2 ↔ σ₂.SameCycle (eDart d1) (eDart d2) := by
          constructor
          · rintro ⟨z, hz⟩
            exact ⟨z, by rw [hpow, hz]⟩
          · rintro ⟨z, hz⟩
            exact ⟨z, eDart.injective (by rw [← hpow, hz])⟩
        rw [h1, hrot]
        simp [eDart]
    · unfold numFaces
      rw [h_iso]
      congr 1
      have hfp : facePerm G₂ σ₂ = eDart.permCongr (facePerm G₁ σ) := by
        apply Equiv.ext; intro d
        have hsymm : eDart.symm d.symm = (eDart.symm d).symm := by
          apply Dart.ext; rfl
        simp [facePerm, σ₂, Equiv.permCongr_apply, hsymm]
      have hsc : ∀ d1 d2 : G₁.Dart,
          (facePerm G₁ σ).SameCycle d1 d2 ↔ (facePerm G₂ σ₂).SameCycle (eDart d1) (eDart d2) := by
        intro d1 d2
        rw [hfp]
        constructor
        · rintro ⟨z, hz⟩
          refine ⟨z, ?_⟩
          have h1 : (eDart.permCongr (facePerm G₁ σ)) ^ z = eDart.permCongr ((facePerm G₁ σ) ^ z) :=
            (map_zpow (Equiv.permCongrHom eDart) (facePerm G₁ σ) z).symm
          rw [h1]; simp [Equiv.permCongr_apply, hz]
        · rintro ⟨z, hz⟩
          refine ⟨z, ?_⟩
          have h1 : (eDart.permCongr (facePerm G₁ σ)) ^ z = eDart.permCongr ((facePerm G₁ σ) ^ z) :=
            (map_zpow (Equiv.permCongrHom eDart) (facePerm G₁ σ) z).symm
          rw [h1] at hz
          simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hz
          exact eDart.injective hz
      let fq : Quotient (Equiv.Perm.SameCycle.setoid (facePerm G₁ σ)) ≃
          Quotient (Equiv.Perm.SameCycle.setoid (facePerm G₂ σ₂)) :=
        { toFun := Quotient.lift (fun d => Quotient.mk _ (eDart d))
            (fun d1 d2 h => Quotient.sound ((hsc d1 d2).mp h))
          invFun := Quotient.lift (fun d => Quotient.mk _ (eDart.symm d))
            (fun d1 d2 h => Quotient.sound ((hsc (eDart.symm d1) (eDart.symm d2)).mpr (by
              have h' : (facePerm G₂ σ₂).SameCycle d1 d2 := h
              simpa using h')))
          left_inv := fun q => by induction q using Quotient.ind; simp
          right_inv := fun q => by induction q using Quotient.ind; simp }
      exact Nat.card_congr fq
  constructor
  · rintro ⟨σ, hrot, heul⟩
    refine ⟨eDart.permCongr σ, (hconj σ).1.mp hrot, ?_⟩
    rw [← hV, ← hE, ← (hconj σ).2, ← hC]
    exact heul
  · rintro ⟨σ₂, hrot₂, heul₂⟩
    let σ := eDart.symm.permCongr σ₂
    have hσ₂ : eDart.permCongr σ = σ₂ := by
      apply Equiv.ext; intro d; simp [σ, Equiv.permCongr_apply]
    have hc := hconj σ
    rw [hσ₂] at hc
    refine ⟨σ, hc.1.mpr hrot₂, ?_⟩
    rw [hV, hE, hc.2, hC]
    exact heul₂

-- Standard K_{3,3} on Fin 6: {0, 1, 2} x {3, 4, 5}
def isK33Edge (u v : Fin 6) : Bool :=
  ((u.val ≤ 2) && (3 ≤ v.val)) || ((v.val ≤ 2) && (3 ≤ u.val))

lemma isK33Edge_symm (u v : Fin 6) : isK33Edge u v = isK33Edge v u := by revert u v; decide
lemma isK33Edge_irrefl (u : Fin 6) : isK33Edge u u = false := by revert u; decide

abbrev K33 : SimpleGraph (Fin 6) where
  Adj u v := isK33Edge u v = true
  symm := ⟨fun u v h => by rw [isK33Edge_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [isK33Edge_irrefl] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel K33.Adj := fun u v => inferInstanceAs (Decidable (isK33Edge u v = true))

-- Explicit torus rotation on K33 (showing 1 is in the genus set, so sInf is nonempty!)
def rotKNext (u v : Fin 6) : Fin 6 :=
  match u.val, v.val with
  | 0, 3 => 5 | 0, 5 => 4 | 0, 4 => 3
  | 1, 3 => 5 | 1, 5 => 4 | 1, 4 => 3
  | 2, 3 => 4 | 2, 4 => 5 | 2, 5 => 3
  | 3, 0 => 2 | 3, 2 => 1 | 3, 1 => 0
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 0
  | 5, 0 => 1 | 5, 1 => 2 | 5, 2 => 0
  | _, _ => v

def rotKPrev (u v : Fin 6) : Fin 6 :=
  match u.val, v.val with
  | 0, 5 => 3 | 0, 4 => 5 | 0, 3 => 4
  | 1, 5 => 3 | 1, 4 => 5 | 1, 3 => 4
  | 2, 4 => 3 | 2, 5 => 4 | 2, 3 => 5
  | 3, 2 => 0 | 3, 1 => 2 | 3, 0 => 1
  | 4, 1 => 0 | 4, 2 => 1 | 4, 0 => 2
  | 5, 1 => 0 | 5, 2 => 1 | 5, 0 => 2
  | _, _ => v

def σK : Equiv.Perm K33.Dart where
  toFun d := ⟨(d.fst, rotKNext d.fst d.snd), by
    have h : isK33Edge d.fst d.snd = true := d.adj; change isK33Edge d.fst _ = true; generalize d.fst = u at h ⊢; generalize d.snd = v at h ⊢; revert u v h; decide⟩
  invFun d := ⟨(d.fst, rotKPrev d.fst d.snd), by
    have h : isK33Edge d.fst d.snd = true := d.adj; change isK33Edge d.fst _ = true; generalize d.fst = u at h ⊢; generalize d.snd = v at h ⊢; revert u v h; decide⟩
  left_inv d := by
    cases d with | mk p hp =>
    rcases p with ⟨u, v⟩
    apply Dart.ext; apply Prod.ext
    · rfl
    · change isK33Edge u v = true at hp; revert u v hp; decide
  right_inv d := by
    cases d with | mk p hp =>
    rcases p with ⟨u, v⟩
    apply Dart.ext; apply Prod.ext
    · rfl
    · change isK33Edge u v = true at hp; revert u v hp; decide

lemma σK_isRotation : IsRotation K33 σK := by
  intro d1 d2
  constructor
  · rintro ⟨z, hz⟩
    have hfst : ∀ (z : ℤ) (d : K33.Dart), ((σK ^ z) d).fst = d.fst := by
      intro z
      induction z using Int.induction_on with
      | zero => intro d; rfl
      | succ n ih =>
        intro d
        rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply]
        exact ih d
      | pred n ih =>
        intro d
        rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, Equiv.Perm.mul_apply, zpow_neg_one]
        exact ih d
    rw [← hz, hfst]
  · intro hfst
    have hfin : ∀ (u v w : Fin 6), isK33Edge u v = true → isK33Edge u w = true →
        ∃ k : Fin 3, Nat.iterate (rotKNext u) k.val v = w := by decide
    obtain ⟨k, hk⟩ := hfin d1.fst d1.snd d2.snd d1.adj (hfst ▸ d2.adj)
    refine ⟨(k.val : ℤ), ?_⟩
    have hpow : ∀ (n : ℕ) (d : K33.Dart),
        ((σK ^ (n : ℤ)) d).fst = d.fst ∧ ((σK ^ (n : ℤ)) d).snd = Nat.iterate (rotKNext d.fst) n d.snd := by
      intro n
      induction n with
      | zero => intro d; simp
      | succ n ih =>
        intro d
        rw [Nat.cast_succ, add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, Function.iterate_succ_apply']
        refine ⟨(ih d).1, ?_⟩
        change rotKNext ((σK ^ (n : ℤ)) d).toProd.1 ((σK ^ (n : ℤ)) d).toProd.2 = _
        rw [(ih d).1, (ih d).2]
    apply Dart.ext; apply Prod.ext
    · rw [(hpow k.val d1).1, hfst]
    · rw [(hpow k.val d1).2, hk]

def faceKStep (p : Fin 6 × Fin 6) : Fin 6 × Fin 6 := (p.2, rotKNext p.2 p.1)

def orbitKMin (p : Fin 6 × Fin 6) : Fin 3 :=
  match p.1.val, p.2.val with
  | 0, 3 => 0 | 0, 4 => 1 | 0, 5 => 1 | 1, 3 => 1 | 1, 4 => 1 | 1, 5 => 2
  | 2, 3 => 2 | 2, 4 => 0 | 2, 5 => 1 | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 0
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 1 | 5, 0 => 1 | 5, 1 => 1 | 5, 2 => 2
  | _, _ => 0

lemma orbitKMin_step (u v : Fin 6) (h : K33.Adj u v) :
    orbitKMin (faceKStep (u, v)) = orbitKMin (u, v) := by
  change isK33Edge u v = true at h; revert u v h; decide

lemma sameCycle_K_iff (d1 d2 : K33.Dart) :
    (facePerm K33 σK).SameCycle d1 d2 ↔ orbitKMin d1.toProd = orbitKMin d2.toProd := by
  have hfp : ∀ d : K33.Dart, ((facePerm K33 σK) d).toProd = faceKStep d.toProd := fun _ => rfl
  have hiter : ∀ (n : ℕ) (d : K33.Dart),
      (((facePerm K33 σK) ^ (n : ℤ)) d).toProd = Nat.iterate faceKStep n d.toProd := by
    intro n
    induction n with
    | zero => intro d; rfl
    | succ n ih =>
      intro d
      rw [Nat.cast_succ, add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, Function.iterate_succ_apply', hfp, ih]
  constructor
  · rintro ⟨z, hz⟩
    have hinv : ∀ (z : ℤ) (d : K33.Dart),
        orbitKMin (((facePerm K33 σK) ^ z) d).toProd = orbitKMin d.toProd := by
      intro z
      induction z using Int.induction_on with
      | zero => intro d; simp
      | succ n ih =>
        intro d
        rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, hfp]
        rw [orbitKMin_step _ _ (((facePerm K33 σK) ^ (n : ℤ)) d).adj, ih]
      | pred n ih =>
        intro d
        have hstep := orbitKMin_step _ _ (((facePerm K33 σK) ^ (-(n : ℤ) - 1)) d).adj
        have hback : faceKStep (((facePerm K33 σK) ^ (-(n : ℤ) - 1)) d).toProd =
            (((facePerm K33 σK) ^ (-(n : ℤ))) d).toProd := by
          rw [← hfp]
          have h1 : (facePerm K33 σK) (((facePerm K33 σK) ^ (-(n : ℤ) - 1)) d) =
              ((facePerm K33 σK) ^ (-(n : ℤ))) d := by
            rw [← Equiv.Perm.mul_apply, perm_mul_zpow_pred]
          exact congrArg SimpleGraph.Dart.toProd h1
        rw [← hstep, hback, ih]
    rw [← hz]; exact (hinv z d1).symm
  · intro heq
    have hreach : ∀ (u1 v1 u2 v2 : Fin 6), isK33Edge u1 v1 = true → isK33Edge u2 v2 = true →
        orbitKMin (u1, v1) = orbitKMin (u2, v2) →
        ∃ k : Fin 12, Nat.iterate faceKStep k.val (u1, v1) = (u2, v2) := by decide
    obtain ⟨k, hk⟩ := hreach d1.fst d1.snd d2.fst d2.snd d1.adj d2.adj heq
    refine ⟨(k.val : ℤ), ?_⟩
    apply Dart.ext; rw [hiter k.val d1]; exact hk

lemma K33_connected : K33.Connected := by
  refine ⟨fun u v => ?_⟩
  have hreach : ∀ x : Fin 6, K33.Reachable x 0 := by
    intro x
    fin_cases x
    · exact Reachable.refl _
    · exact (Adj.reachable (by decide : isK33Edge 1 3 = true)).trans (Adj.reachable (by decide : isK33Edge 3 0 = true))
    · exact (Adj.reachable (by decide : isK33Edge 2 3 = true)).trans (Adj.reachable (by decide : isK33Edge 3 0 = true))
    · exact Adj.reachable (by decide : isK33Edge 3 0 = true)
    · exact Adj.reachable (by decide : isK33Edge 4 0 = true)
    · exact Adj.reachable (by decide : isK33Edge 5 0 = true)
  exact (hreach u).trans (hreach v).symm

lemma K33_edgeSet_ncard : K33.edgeSet.ncard = 9 := by
  let isKE : Sym2 (Fin 6) → Bool := Sym2.lift ⟨isK33Edge, isK33Edge_symm⟩
  have heq : K33.edgeSet = (Finset.univ.filter fun e : Sym2 (Fin 6) => isKE e = true : Finset (Sym2 (Fin 6))) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp [isKE, K33]
  rw [heq, Set.ncard_coe_finset]
  decide

lemma K33_no_isolated : {v : Fin 6 | ∀ w : Fin 6, ¬ K33.Adj v w} = ∅ := by
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall, Classical.not_not]
  have h : ∀ v : Fin 6, ∃ w : Fin 6, isK33Edge v w = true := by decide
  exact h v

def faceRepK : Fin 3 → K33.Dart
  | ⟨0, _⟩ => ⟨(0, 3), by decide⟩
  | ⟨1, _⟩ => ⟨(0, 5), by decide⟩
  | ⟨2, _⟩ => ⟨(1, 5), by decide⟩

lemma numFaces_σK : numFaces K33 σK = 3 := by
  unfold numFaces
  rw [K33_no_isolated, Set.ncard_empty, add_zero]
  have hrep : ∀ i : Fin 3, orbitKMin (faceRepK i).toProd = i := by
    intro i; fin_cases i <;> rfl
  let eqv : Quotient (Equiv.Perm.SameCycle.setoid (facePerm K33 σK)) ≃ Fin 3 :=
    { toFun := Quotient.lift (fun d => orbitKMin d.toProd)
        (fun d1 d2 h => (sameCycle_K_iff d1 d2).mp h)
      invFun := fun i => Quotient.mk _ (faceRepK i)
      left_inv := fun q => by
        induction q using Quotient.ind with | _ d =>
        apply Quotient.sound
        exact (sameCycle_K_iff (faceRepK (orbitKMin d.toProd)) d).mpr (hrep (orbitKMin d.toProd))
      right_inv := fun i => hrep i }
  rw [Nat.card_congr eqv, Nat.card_fin]

-- Every rotation system of K33 has at most 4 faces (because every face cycle has length ≥ 4!)
lemma numFaces_K33_le_four (σ : Equiv.Perm K33.Dart) (hrot : IsRotation K33 σ) :
    numFaces K33 σ ≤ 4 := by
  unfold numFaces
  rw [K33_no_isolated, Set.ncard_empty, add_zero]
  set φ := facePerm K33 σ
  -- Show σ has no fixed points (every vertex of K33 has degree 3 ≥ 2!)
  have hσ_ne : ∀ d : K33.Dart, σ d ≠ d := by
    intro d hfix
    have hdeg : ∀ u v : Fin 6, isK33Edge u v = true → ∃ w : Fin 6, isK33Edge u w = true ∧ w ≠ v := by decide
    obtain ⟨w, hw, hne⟩ := hdeg d.fst d.snd d.adj
    let d' : K33.Dart := ⟨(d.fst, w), hw⟩
    have hsc : σ.SameCycle d d' := (hrot d d').mpr rfl
    rcases hsc with ⟨z, hz⟩
    have hpow_fix : ∀ z : ℤ, (σ ^ z) d = d := by
      have hinv : σ⁻¹ d = d := by
        calc σ⁻¹ d = σ⁻¹ (σ d) := by rw [hfix]
          _ = d := σ.symm_apply_apply d
      intro z
      induction z using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hfix, ih]
      | pred n ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih]
    rw [hpow_fix] at hz
    have : d.snd = w := congrArg (fun x : K33.Dart => x.toProd.2) hz
    exact hne this.symm
  -- Note: (φ d).fst = d.snd for every dart d!
  have hφ_fst : ∀ d : K33.Dart, (φ d).fst = d.snd := by
    intro d
    have hsc : σ.SameCycle d.symm (σ d.symm) := ⟨1, by simp⟩
    have heq := (hrot d.symm (σ d.symm)).mp hsc
    exact heq.symm
  -- No dart has φ^1 d = d, φ^2 d = d, or φ^3 d = d!
  have hφ1 : ∀ d : K33.Dart, φ d ≠ d := by
    intro d h
    have := congrArg (fun x : K33.Dart => x.toProd.1) h
    rw [hφ_fst] at this
    exact K33.ne_of_adj d.adj this.symm
  have hφ2 : ∀ d : K33.Dart, φ (φ d) ≠ d := by
    intro d h
    have hfst : (φ (φ d)).fst = d.fst := congrArg (fun x : K33.Dart => x.toProd.1) h
    rw [hφ_fst] at hfst
    -- So (φ d).snd = d.fst and (φ d).fst = d.snd, i.e., φ d = d.symm, i.e., σ d.symm = d.symm!
    have hsym : σ d.symm = d.symm := by
      apply Dart.ext; apply Prod.ext
      · exact hφ_fst d
      · exact hfst
    exact hσ_ne d.symm hsym
  have hφ3 : ∀ d : K33.Dart, φ (φ (φ d)) ≠ d := by
    intro d h
    have ha : K33.Adj d.fst d.snd := d.adj
    have hb : K33.Adj d.snd (φ d).snd := by
      have := (φ d).adj; rwa [hφ_fst] at this
    have hc : K33.Adj (φ d).snd d.fst := by
      have h1 := (φ (φ d)).adj
      rw [hφ_fst] at h1
      have h2 : (φ (φ d)).snd = d.fst := by
        have := congrArg (fun x : K33.Dart => x.toProd.1) h
        rwa [hφ_fst] at this
      rwa [h2] at h1
    have hnotri : ∀ a b c : Fin 6, isK33Edge a b = true → isK33Edge b c = true → ¬ isK33Edge c a = true := by decide
    exact hnotri d.fst d.snd (φ d).snd ha hb hc
  -- Therefore for every d, {d, φ d, φ² d, φ³ d} are 4 distinct elements in the same fiber of Quotient.mk!
  letI : Fintype K33.Dart := inferInstance
  letI : DecidableEq K33.Dart := Classical.decEq _
  let qmap : K33.Dart → Quotient (Equiv.Perm.SameCycle.setoid φ) := Quotient.mk _
  letI : Fintype (Quotient (Equiv.Perm.SameCycle.setoid φ)) := Fintype.ofFinite _
  letI : DecidableEq (Quotient (Equiv.Perm.SameCycle.setoid φ)) := Classical.decEq _
  have hinv_φ : ∀ x : K33.Dart, φ⁻¹ (φ x) = x := fun x => φ.symm_apply_apply x
  have hfiber : ∀ q : Quotient (Equiv.Perm.SameCycle.setoid φ),
      4 ≤ (Finset.univ.filter fun d : K33.Dart => qmap d = q).card := by
    intro q
    induction q using Quotient.ind with | _ d =>
    let S4 : Finset K33.Dart := {d, φ d, φ (φ d), φ (φ (φ d))}
    have hsub : S4 ⊆ Finset.univ.filter fun x : K33.Dart => qmap x = qmap d := by
      intro x hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ x, ?_⟩
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rfl
      · exact Quotient.sound ⟨-1, by simp⟩
      · exact Quotient.sound ⟨-2, by
          show (φ ^ (-2 : ℤ)) (φ (φ d)) = d
          have : φ ^ (-2 : ℤ) = (φ⁻¹) * (φ⁻¹) := by rfl
          rw [this, Equiv.Perm.mul_apply, hinv_φ, hinv_φ]⟩
      · exact Quotient.sound ⟨-3, by
          show (φ ^ (-3 : ℤ)) (φ (φ (φ d))) = d
          have : φ ^ (-3 : ℤ) = (φ⁻¹) * ((φ⁻¹) * (φ⁻¹)) := by rfl
          rw [this, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv_φ, hinv_φ, hinv_φ]⟩
    have hcard4 : S4.card = 4 := by
      have h01 : d ≠ φ d := (hφ1 d).symm
      have h02 : d ≠ φ (φ d) := (hφ2 d).symm
      have h03 : d ≠ φ (φ (φ d)) := (hφ3 d).symm
      have h12 : φ d ≠ φ (φ d) := fun h => hφ1 d (φ.injective h).symm
      have h13 : φ d ≠ φ (φ (φ d)) := fun h => hφ2 d (φ.injective h).symm
      have h23 : φ (φ d) ≠ φ (φ (φ d)) := fun h => hφ1 (φ d) (φ.injective h).symm
      simp [S4, h01, h02, h03, h12, h13, h23]
    calc 4 = S4.card := hcard4.symm
      _ ≤ (Finset.univ.filter fun x : K33.Dart => qmap x = qmap d).card := Finset.card_le_card hsub
  have hsum := Finset.card_eq_sum_card_fiberwise (f := qmap) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  have h4le : 4 * Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid φ)) ≤ Fintype.card K33.Dart := by
    calc 4 * Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid φ))
        = ∑ _q : Quotient (Equiv.Perm.SameCycle.setoid φ), 4 := by simp [mul_comm]
      _ ≤ ∑ q : Quotient (Equiv.Perm.SameCycle.setoid φ),
            (Finset.univ.filter fun d : K33.Dart => qmap d = q).card :=
          Finset.sum_le_sum fun q _ => hfiber q
      _ = Fintype.card K33.Dart := hsum.symm
  have hdart_card : Fintype.card K33.Dart = 18 := by
    let eD : K33.Dart ≃ {p : Fin 6 × Fin 6 // isK33Edge p.1 p.2 = true} :=
      { toFun := fun d => ⟨d.toProd, d.adj⟩
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.card_congr eD]
    decide
  rw [Nat.card_eq_fintype_card]
  omega

lemma genus_K33_ge_one : 1 ≤ genus K33 := by
  unfold genus
  have hC : Nat.card K33.ConnectedComponent = 1 := by
    haveI : Unique K33.ConnectedComponent :=
      { default := K33.connectedComponentMk 0
        uniq := fun c => by
          induction c using ConnectedComponent.ind with | _ v =>
          exact ConnectedComponent.eq.mpr (K33_connected v 0) }
    exact Nat.card_unique
  have hV : Nat.card (Fin 6) = 6 := by simp
  have h1mem : 1 ∈ {g : ℕ | ∃ σ : Equiv.Perm K33.Dart, IsRotation K33 σ ∧
      (Nat.card (Fin 6) : ℤ) - (K33.edgeSet.ncard : ℤ) + (numFaces K33 σ : ℤ) =
        2 * (Nat.card K33.ConnectedComponent : ℤ) - 2 * (g : ℤ)} := by
    refine ⟨σK, σK_isRotation, ?_⟩
    rw [hV, K33_edgeSet_ncard, numFaces_σK, hC]
    norm_num
  refine le_csInf ⟨1, h1mem⟩ ?_
  rintro g ⟨σ, hrot, heul⟩
  rw [hV, K33_edgeSet_ncard, hC] at heul
  have hF := numFaces_K33_le_four σ hrot
  omega

-- Graph isomorphisms H1.coe ≃g K33 and H2.coe ≃g K33
def isoH1 : H1.coe ≃g K33 where
  toFun v := ⟨v.1.val, Nat.lt_succ_of_le (show v.1.val ≤ 5 from v.2)⟩
  invFun u := ⟨⟨u.val, by omega⟩, show u.val ≤ 5 from Nat.le_of_lt_succ u.isLt⟩
  left_inv v := by ext; rfl
  right_inv u := by ext; rfl
  map_rel_iff' {u v} := by
    rcases u with ⟨u, hu⟩
    rcases v with ⟨v, hv⟩
    change isK33Edge ⟨u.val, _⟩ ⟨v.val, _⟩ = true ↔ isH1Edge u v = true
    revert u hu v hv; decide

def isoH2 : H2.coe ≃g K33 where
  toFun v := ⟨if v.1.val ≤ 1 then v.1.val else v.1.val - 4, by
    have hv : v.1.val ≤ 1 ∨ 6 ≤ v.1.val := v.2
    have hlt := v.1.isLt
    split_ifs <;> omega⟩
  invFun u := ⟨⟨if u.val ≤ 1 then u.val else u.val + 4, by
    have hlt := u.isLt; split_ifs <;> omega⟩, by
    show (if u.val ≤ 1 then u.val else u.val + 4) ≤ 1 ∨ 6 ≤ (if u.val ≤ 1 then u.val else u.val + 4)
    have hlt := u.isLt; split_ifs <;> omega⟩
  left_inv v := by
    rcases v with ⟨⟨v, hvlt⟩, hv⟩
    have hv' : v ≤ 1 ∨ 6 ≤ v := hv
    ext
    dsimp
    split_ifs <;> omega
  right_inv u := by
    rcases u with ⟨u, hult⟩
    ext
    dsimp
    split_ifs <;> omega
  map_rel_iff' {u v} := by
    rcases u with ⟨u, hu⟩
    rcases v with ⟨v, hv⟩
    change isK33Edge _ _ = true ↔ isH2Edge u v = true
    revert u hu v hv; decide

lemma Hfam_valid (i j : Fin 2) (hij : i ≠ j) :
    Disjoint (Hfam i).edgeSet (Hfam j).edgeSet ∧ ((Hfam i).verts ∩ (Hfam j).verts).ncard ≤ 2 := by
  have hdisj : Disjoint H1.edgeSet H2.edgeSet := by
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with | _ u v =>
    rw [Subgraph.mem_edgeSet] at he1 he2
    have he1' : isH1Edge u v = true := he1
    have he2' : isH2Edge u v = true := he2
    have : ∀ u v : Fin 10, ¬ (isH1Edge u v = true ∧ isH2Edge u v = true) := by decide
    exact this u v ⟨he1', he2'⟩
  have hinter : (H1.verts ∩ H2.verts).ncard ≤ 2 := by
    have hsub : H1.verts ∩ H2.verts ⊆ ({(0 : Fin 10), (1 : Fin 10)} : Finset (Fin 10)) := by
      intro x hx
      have hx1 : x.val ≤ 5 := hx.1
      have hx2 : x.val ≤ 1 ∨ 6 ≤ x.val := hx.2
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      have : x.val = 0 ∨ x.val = 1 := by omega
      rcases this with h0 | h1
      · left; exact Fin.ext h0
      · right; exact Fin.ext h1
    calc (H1.verts ∩ H2.verts).ncard
        ≤ (({(0 : Fin 10), (1 : Fin 10)} : Finset (Fin 10)) : Set (Fin 10)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = ({(0 : Fin 10), (1 : Fin 10)} : Finset (Fin 10)).card := Set.ncard_coe_finset _
      _ ≤ 2 := by decide
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨hdisj, hinter⟩
  · exact ⟨hdisj.symm, by rw [Set.inter_comm]; exact hinter⟩
  · exact absurd rfl hij

end MO159627Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159627.main) := by
  intro hmain
  have hle := hmain (Fin 10) MO159627Disproof.G 2 MO159627Disproof.Hfam MO159627Disproof.Hfam_valid
  rw [Fin.sum_univ_two] at hle
  have h1 : 1 ≤ OMA.S_mo_159627.genus MO159627Disproof.H1.coe := by
    rw [MO159627Disproof.genus_congr MO159627Disproof.isoH1]
    exact MO159627Disproof.genus_K33_ge_one
  have h2 : 1 ≤ OMA.S_mo_159627.genus MO159627Disproof.H2.coe := by
    rw [MO159627Disproof.genus_congr MO159627Disproof.isoH2]
    exact MO159627Disproof.genus_K33_ge_one
  have hG : OMA.S_mo_159627.genus MO159627Disproof.G ≤ 1 := MO159627Disproof.genus_G_le_one
  change OMA.S_mo_159627.genus MO159627Disproof.H1.coe +
    OMA.S_mo_159627.genus MO159627Disproof.H2.coe ≤
    OMA.S_mo_159627.genus MO159627Disproof.G at hle
  omega

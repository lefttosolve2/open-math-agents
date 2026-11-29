import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R1

namespace OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R1.H1Proof

open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open SimpleGraph

structure DartInfo where
  src : Fin 16
  dst : Fin 16
  sh : ZMod 13
  rot : Fin 60
  rotInv : Fin 60
  sym : Fin 60
  edge : Fin 30
  orb : Fin 16
  pos : Fin 7
  pot : ZMod 13
  rotPos : Fin 4
  deriving DecidableEq

def dartTable : Vector DartInfo 60 := #v[
  ⟨0, 10, 12, 1, 3, 40, 0, 0, 0, 0, 0⟩,
  ⟨0, 12, 12, 2, 0, 49, 1, 1, 0, 0, 1⟩,
  ⟨0, 2, 0, 3, 1, 9, 2, 2, 0, 0, 2⟩,
  ⟨0, 1, 0, 0, 2, 5, 3, 3, 0, 0, 3⟩,
  ⟨1, 10, 12, 5, 7, 41, 4, 4, 0, 0, 0⟩,
  ⟨1, 0, 0, 6, 4, 3, 3, 0, 2, 0, 1⟩,
  ⟨1, 2, 0, 7, 5, 8, 5, 3, 1, 0, 2⟩,
  ⟨1, 3, 0, 4, 6, 13, 6, 5, 0, 0, 3⟩,
  ⟨2, 1, 0, 9, 11, 6, 5, 5, 4, 0, 0⟩,
  ⟨2, 0, 0, 10, 8, 2, 2, 3, 2, 0, 1⟩,
  ⟨2, 9, 0, 11, 9, 35, 7, 2, 1, 0, 2⟩,
  ⟨2, 8, 0, 8, 10, 31, 8, 6, 0, 0, 3⟩,
  ⟨3, 6, 0, 13, 15, 25, 9, 7, 0, 0, 0⟩,
  ⟨3, 1, 0, 14, 12, 7, 6, 4, 6, 0, 1⟩,
  ⟨3, 4, 0, 15, 13, 17, 10, 5, 1, 0, 2⟩,
  ⟨3, 5, 0, 12, 14, 21, 11, 8, 0, 0, 3⟩,
  ⟨4, 5, 0, 17, 19, 22, 12, 9, 0, 0, 0⟩,
  ⟨4, 3, 0, 18, 16, 14, 10, 8, 2, 0, 1⟩,
  ⟨4, 8, 0, 19, 17, 30, 13, 5, 2, 0, 2⟩,
  ⟨4, 7, 0, 16, 18, 28, 14, 4, 3, 12, 3⟩,
  ⟨5, 6, 0, 21, 23, 26, 15, 14, 0, 0, 0⟩,
  ⟨5, 3, 0, 22, 20, 15, 11, 7, 2, 0, 1⟩,
  ⟨5, 4, 0, 23, 21, 16, 12, 8, 1, 0, 2⟩,
  ⟨5, 7, 0, 20, 22, 27, 16, 9, 1, 0, 3⟩,
  ⟨6, 7, 12, 25, 26, 29, 17, 14, 1, 0, 0⟩,
  ⟨6, 3, 0, 26, 24, 12, 9, 4, 5, 0, 1⟩,
  ⟨6, 5, 0, 24, 25, 20, 15, 7, 1, 0, 2⟩,
  ⟨7, 5, 0, 28, 29, 23, 16, 14, 2, 12, 0⟩,
  ⟨7, 4, 0, 29, 27, 19, 14, 9, 2, 0, 1⟩,
  ⟨7, 6, 1, 27, 28, 24, 17, 4, 4, 12, 2⟩,
  ⟨8, 4, 0, 31, 33, 18, 13, 4, 2, 12, 0⟩,
  ⟨8, 2, 0, 32, 30, 11, 8, 5, 3, 0, 1⟩,
  ⟨8, 9, 0, 33, 31, 34, 18, 6, 1, 0, 2⟩,
  ⟨8, 10, 0, 30, 32, 38, 19, 10, 0, 0, 3⟩,
  ⟨9, 8, 0, 35, 37, 32, 18, 10, 2, 0, 0⟩,
  ⟨9, 2, 0, 36, 34, 10, 7, 6, 2, 0, 1⟩,
  ⟨9, 11, 0, 37, 35, 42, 20, 2, 2, 0, 2⟩,
  ⟨9, 10, 0, 34, 36, 39, 21, 1, 3, 12, 3⟩,
  ⟨10, 8, 0, 39, 41, 33, 19, 4, 1, 12, 0⟩,
  ⟨10, 9, 0, 40, 38, 37, 21, 10, 1, 0, 1⟩,
  ⟨10, 0, 1, 41, 39, 0, 0, 1, 4, 12, 2⟩,
  ⟨10, 1, 1, 38, 40, 4, 4, 0, 1, 12, 3⟩,
  ⟨11, 9, 0, 43, 45, 36, 20, 1, 2, 12, 0⟩,
  ⟨11, 14, 0, 44, 42, 56, 22, 2, 3, 0, 1⟩,
  ⟨11, 13, 0, 45, 43, 50, 23, 11, 0, 0, 2⟩,
  ⟨11, 12, 0, 42, 44, 46, 24, 12, 0, 0, 3⟩,
  ⟨12, 11, 0, 47, 49, 45, 24, 1, 1, 12, 0⟩,
  ⟨12, 13, 0, 48, 46, 53, 25, 12, 1, 0, 1⟩,
  ⟨12, 15, 0, 49, 47, 57, 26, 13, 0, 0, 2⟩,
  ⟨12, 0, 1, 46, 48, 1, 1, 2, 6, 12, 3⟩,
  ⟨13, 11, 0, 51, 53, 44, 23, 12, 2, 0, 0⟩,
  ⟨13, 14, 0, 52, 50, 55, 27, 11, 1, 0, 1⟩,
  ⟨13, 15, 0, 53, 51, 58, 28, 15, 0, 0, 2⟩,
  ⟨13, 12, 0, 50, 52, 47, 25, 13, 2, 0, 3⟩,
  ⟨14, 15, 12, 55, 56, 59, 29, 2, 4, 0, 0⟩,
  ⟨14, 13, 0, 56, 54, 51, 27, 15, 2, 1, 1⟩,
  ⟨14, 11, 0, 54, 55, 43, 22, 11, 2, 0, 2⟩,
  ⟨15, 12, 0, 58, 59, 48, 26, 2, 5, 12, 0⟩,
  ⟨15, 13, 0, 59, 57, 52, 28, 13, 1, 0, 1⟩,
  ⟨15, 14, 1, 57, 58, 54, 29, 15, 1, 0, 2⟩]

def infoSrc (d : Fin 60) : Fin 16 := dartTable[d].src
def infoDst (d : Fin 60) : Fin 16 := dartTable[d].dst
def infoSh (d : Fin 60) : ZMod 13 := dartTable[d].sh
def infoRot (d : Fin 60) : Fin 60 := dartTable[d].rot
def infoRotInv (d : Fin 60) : Fin 60 := dartTable[d].rotInv
def infoSym (d : Fin 60) : Fin 60 := dartTable[d].sym
def infoEdge (d : Fin 60) : Fin 30 := dartTable[d].edge
def infoOrb (d : Fin 60) : Fin 16 := dartTable[d].orb
def infoPos (d : Fin 60) : Fin 7 := dartTable[d].pos
def infoPot (d : Fin 60) : ZMod 13 := dartTable[d].pot
def infoRotPos (d : Fin 60) : Fin 4 := dartTable[d].rotPos
def step0 (d : Fin 60) : Fin 60 := infoRot (infoSym d)

def degVec : Vector ℕ 16 := #v[4, 4, 4, 4, 4, 4, 3, 3, 4, 4, 4, 4, 4, 4, 3, 3]
def vtxRepVec : Vector (Fin 60) 16 := #v[0, 4, 8, 12, 16, 20, 24, 27, 30, 34, 38, 42, 46, 50, 54, 57]
def edgeRepVec : Vector (Fin 60) 30 := #v[0, 1, 2, 3, 4, 6, 7, 10, 11, 12, 14, 15, 16, 18, 19, 20, 23, 24, 32, 33, 36, 37, 43, 44, 45, 47, 48, 51, 52, 54]
def orbLenVec : Vector ℕ 16 := #v[3, 5, 7, 3, 7, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
def orbRepVec : Vector (Fin 60) 16 := #v[0, 1, 2, 3, 4, 7, 11, 12, 15, 16, 33, 44, 45, 48, 20, 52]
def orbShiftVec : Vector (ZMod 13) 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1]
def bfsDistVec : Vector ℕ 16 := #v[0, 1, 1, 2, 3, 3, 3, 4, 2, 2, 3, 3, 4, 4, 4, 5]
def bfsDartVec : Vector (Fin 60) 16 := #v[0, 5, 9, 13, 18, 21, 25, 28, 31, 35, 39, 42, 46, 50, 56, 58]

def deg0 (i : Fin 16) : ℕ := degVec[i]
def vtxRep (i : Fin 16) : Fin 60 := vtxRepVec[i]
def edgeRep (x : Fin 30) : Fin 60 := edgeRepVec[x]
def orbLen (o : Fin 16) : ℕ := orbLenVec[o]
def orbRep (o : Fin 16) : Fin 60 := orbRepVec[o]
def orbShift (o : Fin 16) : ZMod 13 := orbShiftVec[o]
def bfsDist (i : Fin 16) : ℕ := bfsDistVec[i]
def bfsDart (i : Fin 16) : Fin 60 := bfsDartVec[i]

def findDart (i j : Fin 16) (s : ZMod 13) : Fin 60 :=
  match i.val, j.val, s.val with
  | 0, 10, 12 => 0
  | 0, 12, 12 => 1
  | 0, 2, 0 => 2
  | 0, 1, 0 => 3
  | 1, 10, 12 => 4
  | 1, 0, 0 => 5
  | 1, 2, 0 => 6
  | 1, 3, 0 => 7
  | 2, 1, 0 => 8
  | 2, 0, 0 => 9
  | 2, 9, 0 => 10
  | 2, 8, 0 => 11
  | 3, 6, 0 => 12
  | 3, 1, 0 => 13
  | 3, 4, 0 => 14
  | 3, 5, 0 => 15
  | 4, 5, 0 => 16
  | 4, 3, 0 => 17
  | 4, 8, 0 => 18
  | 4, 7, 0 => 19
  | 5, 6, 0 => 20
  | 5, 3, 0 => 21
  | 5, 4, 0 => 22
  | 5, 7, 0 => 23
  | 6, 7, 12 => 24
  | 6, 3, 0 => 25
  | 6, 5, 0 => 26
  | 7, 5, 0 => 27
  | 7, 4, 0 => 28
  | 7, 6, 1 => 29
  | 8, 4, 0 => 30
  | 8, 2, 0 => 31
  | 8, 9, 0 => 32
  | 8, 10, 0 => 33
  | 9, 8, 0 => 34
  | 9, 2, 0 => 35
  | 9, 11, 0 => 36
  | 9, 10, 0 => 37
  | 10, 8, 0 => 38
  | 10, 9, 0 => 39
  | 10, 0, 1 => 40
  | 10, 1, 1 => 41
  | 11, 9, 0 => 42
  | 11, 14, 0 => 43
  | 11, 13, 0 => 44
  | 11, 12, 0 => 45
  | 12, 11, 0 => 46
  | 12, 13, 0 => 47
  | 12, 15, 0 => 48
  | 12, 0, 1 => 49
  | 13, 11, 0 => 50
  | 13, 14, 0 => 51
  | 13, 15, 0 => 52
  | 13, 12, 0 => 53
  | 14, 15, 12 => 54
  | 14, 13, 0 => 55
  | 14, 11, 0 => 56
  | 15, 12, 0 => 57
  | 15, 13, 0 => 58
  | 15, 14, 1 => 59
  | _, _, _ => 0

def tripleOf (d : Fin 60) : Fin 16 × Fin 16 × ZMod 13 := (infoSrc d, infoDst d, infoSh d)

theorem findDart_tripleOf : ∀ d : Fin 60, findDart (infoSrc d) (infoDst d) (infoSh d) = d := by
  decide

theorem tripleOf_inj : Function.Injective tripleOf := by
  intro d₁ d₂ h
  have h1 := findDart_tripleOf d₁
  have h2 := findDart_tripleOf d₂
  have hd := congrArg (fun t => findDart t.1 t.2.1 t.2.2) h
  dsimp [tripleOf] at hd
  rw [h1, h2] at hd
  exact hd

theorem loopless_chk : ∀ d : Fin 60, infoSh d ≠ 0 ∨ infoSrc d ≠ infoDst d := by decide

theorem sym_chk : ∀ d : Fin 60, infoSym (infoSym d) = d ∧ infoSym d ≠ d ∧
    infoSrc (infoSym d) = infoDst d ∧ infoDst (infoSym d) = infoSrc d ∧
    infoSh (infoSym d) = -infoSh d := by decide

theorem rot_inv_chk : ∀ d : Fin 60, infoRotInv (infoRot d) = d ∧ infoRot (infoRotInv d) = d := by
  decide

theorem rot_src_chk : ∀ d : Fin 60, infoSrc (infoRot d) = infoSrc d := by decide

theorem rot_reach_chk : ∀ d : Fin 60,
    (infoRot^[ (infoRotPos d).val ]) (vtxRep (infoSrc d)) = d := by decide

theorem rot_pos_lt_chk : ∀ d : Fin 60, (infoRotPos d).val < deg0 (infoSrc d) := by decide

theorem deg_le_four : ∀ i : Fin 16, deg0 i ≤ 4 := by decide

theorem rot_inj_chk : ∀ i : Fin 16, ∀ r : Fin 4, r.val < deg0 i →
    infoSrc ((infoRot^[r.val]) (vtxRep i)) = i ∧
    infoRotPos ((infoRot^[r.val]) (vtxRep i)) = r := by decide

theorem deg_ge_three : ∀ i : Fin 16, 3 ≤ deg0 i := by decide
theorem deg_0 : deg0 0 = 4 := by decide
theorem deg_6 : deg0 6 = 3 := by decide

theorem edge_sym_chk : ∀ d : Fin 60, infoEdge (infoSym d) = infoEdge d := by decide
theorem edge_rep_chk : ∀ x : Fin 30,
    infoEdge (edgeRep x) = x ∧ (edgeRep x).val < (infoSym (edgeRep x)).val := by decide
theorem edge_cov_chk : ∀ d : Fin 60,
    d = edgeRep (infoEdge d) ∨ d = infoSym (edgeRep (infoEdge d)) := by decide

theorem step_orb_chk : ∀ d : Fin 60, infoOrb (step0 d) = infoOrb d := by decide
theorem orb_rep_chk : ∀ o : Fin 16, infoOrb (orbRep o) = o ∧ infoPos (orbRep o) = 0 ∧
    infoPot (orbRep o) = 0 ∧ 3 ≤ orbLen o ∧ orbLen o ≤ 7 ∧
    (step0^[orbLen o]) (orbRep o) = orbRep o := by decide
theorem pos_lt_chk : ∀ d : Fin 60, (infoPos d).val < orbLen (infoOrb d) := by decide
theorem step_next_chk : ∀ d : Fin 60,
    ((infoPos d).val + 1 < orbLen (infoOrb d) →
      (infoPos (step0 d)).val = (infoPos d).val + 1 ∧ infoPot (step0 d) = infoPot d + infoSh d) ∧
    ((infoPos d).val + 1 = orbLen (infoOrb d) →
      infoPos (step0 d) = 0 ∧ infoPot (step0 d) = 0 ∧
      infoPot d + infoSh d = orbShift (infoOrb d)) := by decide
theorem step_reach_chk : ∀ d : Fin 60,
    (step0^[ (infoPos d).val ]) (orbRep (infoOrb d)) = d := by decide
theorem orb_shift_zero : ∀ o : Fin 16, o.val < 14 → orbShift o = 0 := by decide
theorem orb_len_14 : orbLen 14 = 3 := by decide
theorem orb_len_15 : orbLen 15 = 3 := by decide
theorem orb_shift_14 : orbShift 14 = 12 := by decide
theorem orb_shift_15 : orbShift 15 = 1 := by decide
theorem bfs_chk : ∀ i : Fin 16, i ≠ 0 →
    infoSrc (bfsDart i) = i ∧ infoSh (bfsDart i) = 0 ∧
    bfsDist (infoDst (bfsDart i)) < bfsDist i := by decide
theorem step_10_0_chk : tripleOf 40 = (10, 0, 1) := by decide

def faceSize0 (d0 : Fin 60) : ℕ :=
  if (infoOrb d0).val < 14 then orbLen (infoOrb d0) else 39

def curvTerm0 (d0 : Fin 60) : ℕ := 2730 / faceSize0 d0

theorem curvTerm0_mul : ∀ d0 : Fin 60, curvTerm0 d0 * faceSize0 d0 = 2730 := by decide
theorem curv_nat_pos : ∀ i : Fin 16,
    2730 * deg0 i < 2 * (2730 + ∑ d0 : Fin 60, if infoSrc d0 = i then curvTerm0 d0 else 0) := by
  decide

abbrev V := ZMod 13 × Fin 16
def eV : V ≃ Fin 208 := finProdFinEquiv
def edgeTriples : Finset (Fin 16 × Fin 16 × ZMod 13) := Finset.univ.image tripleOf

def G0 : SimpleGraph V where
  Adj u v := (u.2, v.2, v.1 - u.1) ∈ edgeTriples
  symm := ⟨fun u v h => by
    rcases Finset.mem_image.mp h with ⟨d, -, hd⟩
    refine Finset.mem_image.mpr ⟨infoSym d, Finset.mem_univ _, ?_⟩
    have hs := (sym_chk d).2.2
    have hsrc : infoSrc d = u.2 := congrArg Prod.fst hd
    have hdst : infoDst d = v.2 := congrArg (fun t => t.2.1) hd
    have hsh : infoSh d = v.1 - u.1 := congrArg (fun t => t.2.2) hd
    change (infoSrc (infoSym d), infoDst (infoSym d), infoSh (infoSym d)) = (v.2, u.2, u.1 - v.1)
    rw [hs.1, hs.2.1, hs.2.2, hsrc, hdst, hsh, neg_sub]⟩
  loopless := ⟨fun u h => by
    rcases Finset.mem_image.mp h with ⟨d, -, hd⟩
    have hsh : infoSh d = u.1 - u.1 := congrArg (fun t => t.2.2) hd
    have hsrc : infoSrc d = u.2 := congrArg Prod.fst hd
    have hdst : infoDst d = u.2 := congrArg (fun t => t.2.1) hd
    rw [sub_self] at hsh
    rcases loopless_chk d with hne | hne
    · exact hne hsh
    · exact hne (hsrc.trans hdst.symm)⟩

def G : SimpleGraph (Fin 208) := SimpleGraph.comap eV.symm G0

theorem G_adj_iff (u v : V) : G.Adj (eV u) (eV v) ↔ G0.Adj u v := by simp [G]

theorem G0_adj_of_dart (k : ZMod 13) (d : Fin 60) :
    G0.Adj (k, infoSrc d) (k + infoSh d, infoDst d) := by
  refine Finset.mem_image.mpr ⟨d, Finset.mem_univ _, ?_⟩
  simp [tripleOf, add_sub_cancel_left]

def dartMap (p : ZMod 13 × Fin 60) : G.Dart :=
  ⟨(eV (p.1, infoSrc p.2), eV (p.1 + infoSh p.2, infoDst p.2)), by
    rw [G_adj_iff]
    exact G0_adj_of_dart p.1 p.2⟩

theorem dartMap_fst (p : ZMod 13 × Fin 60) : (dartMap p).fst = eV (p.1, infoSrc p.2) := rfl
theorem dartMap_snd (p : ZMod 13 × Fin 60) : (dartMap p).snd = eV (p.1 + infoSh p.2, infoDst p.2) := rfl

noncomputable def dartEquiv : (ZMod 13 × Fin 60) ≃ G.Dart := by
  refine Equiv.ofBijective dartMap ⟨?_, ?_⟩
  · intro p₁ p₂ h
    have hfst : eV (p₁.1, infoSrc p₁.2) = eV (p₂.1, infoSrc p₂.2) :=
      congrArg (fun x : G.Dart => x.fst) h
    have hsnd : eV (p₁.1 + infoSh p₁.2, infoDst p₁.2) = eV (p₂.1 + infoSh p₂.2, infoDst p₂.2) :=
      congrArg (fun x : G.Dart => x.snd) h
    have hf := eV.injective hfst
    have hs := eV.injective hsnd
    have hk : p₁.1 = p₂.1 := (Prod.ext_iff.mp hf).1
    have hsrc : infoSrc p₁.2 = infoSrc p₂.2 := (Prod.ext_iff.mp hf).2
    have hdst : infoDst p₁.2 = infoDst p₂.2 := (Prod.ext_iff.mp hs).2
    have hsh : infoSh p₁.2 = infoSh p₂.2 := by
      have h1 : p₁.1 + infoSh p₁.2 = p₂.1 + infoSh p₂.2 := (Prod.ext_iff.mp hs).1
      rw [hk] at h1
      exact add_left_cancel h1
    have hd : p₁.2 = p₂.2 := tripleOf_inj (Prod.ext hsrc (Prod.ext hdst hsh))
    exact Prod.ext hk hd
  · intro x
    have hx : G0.Adj (eV.symm x.fst) (eV.symm x.snd) := x.adj
    rcases Finset.mem_image.mp hx with ⟨d, -, hd⟩
    refine ⟨((eV.symm x.fst).1, d), ?_⟩
    have hsrc : infoSrc d = (eV.symm x.fst).2 := congrArg Prod.fst hd
    have hdst : infoDst d = (eV.symm x.snd).2 := congrArg (fun t => t.2.1) hd
    have hsh : infoSh d = (eV.symm x.snd).1 - (eV.symm x.fst).1 := congrArg (fun t => t.2.2) hd
    apply SimpleGraph.Dart.ext
    ext1
    · change eV ((eV.symm x.fst).1, infoSrc d) = x.fst
      rw [hsrc, Prod.mk.eta, eV.apply_symm_apply]
    · change eV ((eV.symm x.fst).1 + infoSh d, infoDst d) = x.snd
      rw [hsh, hdst, add_sub_cancel, Prod.mk.eta, eV.apply_symm_apply]

@[simp]
theorem dartEquiv_apply (p : ZMod 13 × Fin 60) : dartEquiv p = dartMap p := rfl

theorem dartMap_symm (p : ZMod 13 × Fin 60) :
    (dartMap p).symm = dartMap (p.1 + infoSh p.2, infoSym p.2) := by
  have hs := (sym_chk p.2).2.2
  apply SimpleGraph.Dart.ext
  ext1
  · change (dartMap p).snd = eV (p.1 + infoSh p.2, infoSrc (infoSym p.2))
    rw [dartMap_snd, hs.1]
  · change (dartMap p).fst = eV (p.1 + infoSh p.2 + infoSh (infoSym p.2), infoDst (infoSym p.2))
    rw [dartMap_fst, hs.2.1, hs.2.2, add_neg_cancel_right]

-- Connectedness
theorem G0_reach_zero (k : ZMod 13) (i : Fin 16) : G0.Reachable (k, i) (k, 0) := by
  have h : ∀ m : ℕ, ∀ j : Fin 16, bfsDist j = m → G0.Reachable (k, j) (k, 0) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro j hm
      by_cases hj : j = 0
      · subst hj; exact SimpleGraph.Reachable.refl _
      · have hchk := bfs_chk j hj
        set d := bfsDart j
        have hadj : G0.Adj (k, j) (k, infoDst d) := by
          have := G0_adj_of_dart k d
          rw [hchk.1, hchk.2.1, add_zero] at this
          exact this
        have hlt : bfsDist (infoDst d) < m := hm ▸ hchk.2.2
        exact hadj.reachable.trans (ih _ hlt (infoDst d) rfl)
  exact h _ i rfl

theorem G0_step_block (k : ZMod 13) : G0.Reachable (k, 0) (k + 1, 0) := by
  have h1 : G0.Reachable (k, 0) (k, 10) := (G0_reach_zero k 10).symm
  have h2 : G0.Adj (k, 10) (k + 1, 0) := by
    have := G0_adj_of_dart k 40
    have h40 := step_10_0_chk
    dsimp [tripleOf] at h40
    have hsrc : infoSrc 40 = 10 := congrArg Prod.fst h40
    have hdst : infoDst 40 = 0 := congrArg (fun t => t.2.1) h40
    have hsh : infoSh 40 = 1 := congrArg (fun t => t.2.2) h40
    rw [hsrc, hdst, hsh] at this
    exact this
  exact h1.trans h2.reachable

theorem G0_connected : G0.Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ t : ℕ, G0.Reachable (0, 0) ((t : ZMod 13), 0) := by
    intro t
    induction t with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ t ih =>
      push_cast
      exact ih.trans (G0_step_block _)
  have hu : G0.Reachable (0, 0) u := by
    have h1 := h0 u.1.val
    rw [ZMod.natCast_zmod_val] at h1
    exact h1.trans (G0_reach_zero u.1 u.2).symm
  have hv : G0.Reachable (0, 0) v := by
    have h1 := h0 v.1.val
    rw [ZMod.natCast_zmod_val] at h1
    exact h1.trans (G0_reach_zero v.1 v.2).symm
  exact hu.symm.trans hv

theorem G_connected : G.Connected := by
  let iso : G0 ≃g G := { toEquiv := eV, map_rel_iff' := fun {u v} => G_adj_iff u v }
  refine ⟨fun u v => ?_⟩
  obtain ⟨w⟩ := G0_connected.preconnected (eV.symm u) (eV.symm v)
  refine ⟨(w.map iso.toHom).copy (eV.apply_symm_apply u) (eV.apply_symm_apply v)⟩

-- Neighbor set bijections and degree bounds
def neighborToDart (v : Fin 208) : G.neighborSet v ≃ {d : G.Dart // d.fst = v} where
  toFun w := ⟨G.dartOfNeighborSet v w, rfl⟩
  invFun d := ⟨d.1.snd, by have ha := d.1.adj; rw [d.2] at ha; exact ha⟩
  left_inv _ := rfl
  right_inv d := by
    ext1
    apply SimpleGraph.Dart.ext
    ext1
    · exact d.2.symm
    · rfl

noncomputable def fstDartEquiv (k : ZMod 13) (i : Fin 16) :
    {d : G.Dart // d.fst = eV (k, i)} ≃ {d0 : Fin 60 // infoSrc d0 = i} where
  toFun d :=
    ⟨(dartEquiv.symm d.1).2, by
      have hp := dartEquiv.apply_symm_apply d.1
      have hfst : d.1.fst = eV ((dartEquiv.symm d.1).1, infoSrc (dartEquiv.symm d.1).2) := by
        have h1 := congrArg (fun x : G.Dart => x.fst) hp.symm
        rw [dartEquiv_apply, dartMap_fst] at h1
        exact h1
      rw [d.2] at hfst
      exact (Prod.ext_iff.mp (eV.injective hfst)).2.symm⟩
  invFun d0 :=
    ⟨dartMap (k, d0.1), by rw [dartMap_fst, d0.2]⟩
  left_inv d := by
    ext1
    have hp := dartEquiv.apply_symm_apply d.1
    have hfst : d.1.fst = eV ((dartEquiv.symm d.1).1, infoSrc (dartEquiv.symm d.1).2) := by
      have h1 := congrArg (fun x : G.Dart => x.fst) hp.symm
      rw [dartEquiv_apply, dartMap_fst] at h1
      exact h1
    rw [d.2] at hfst
    have hk : (dartEquiv.symm d.1).1 = k := (Prod.ext_iff.mp (eV.injective hfst)).1.symm
    change dartMap (k, (dartEquiv.symm d.1).2) = d.1
    have hp' : dartMap (dartEquiv.symm d.1) = d.1 := hp
    have hp1 : (k, (dartEquiv.symm d.1).2) = dartEquiv.symm d.1 := Prod.ext hk.symm rfl
    rw [hp1]
    exact hp'
  right_inv d0 := by
    ext1
    have := dartEquiv.symm_apply_apply (k, d0.1)
    exact (Prod.ext_iff.mp this).2

def localDartEquiv (i : Fin 16) : {d0 : Fin 60 // infoSrc d0 = i} ≃ Fin (deg0 i) where
  toFun d0 := ⟨(infoRotPos d0.1).val, by
    have hlt := rot_pos_lt_chk d0.1
    rw [d0.2] at hlt
    exact hlt⟩
  invFun r :=
    ⟨(infoRot^[r.val]) (vtxRep i),
      (rot_inj_chk i ⟨r.val, Nat.lt_of_lt_of_le r.isLt (deg_le_four i)⟩ r.isLt).1⟩
  left_inv d0 := by
    ext1
    have h := rot_reach_chk d0.1
    rw [d0.2] at h
    exact h
  right_inv r := by
    have hr := (rot_inj_chk i ⟨r.val, Nat.lt_of_lt_of_le r.isLt (deg_le_four i)⟩ r.isLt).2
    refine Fin.ext ?_
    change (infoRotPos ((infoRot^[r.val]) (vtxRep i))).val = r.val
    exact congrArg Fin.val hr

noncomputable def neighborFinEquiv (k : ZMod 13) (i : Fin 16) :
    G.neighborSet (eV (k, i)) ≃ Fin (deg0 i) :=
  (neighborToDart (eV (k, i))).trans ((fstDartEquiv k i).trans (localDartEquiv i))

theorem G_card_neighbor (k : ZMod 13) (i : Fin 16) :
    Nat.card (G.neighborSet (eV (k, i))) = deg0 i := by
  rw [Nat.card_congr (neighborFinEquiv k i), Nat.card_fin]

theorem G_min_deg (v : Fin 208) : 3 ≤ Nat.card (G.neighborSet v) := by
  have hv : v = eV (eV.symm v) := (eV.apply_symm_apply v).symm
  rw [hv, G_card_neighbor]
  exact deg_ge_three _

-- Non-prism and non-antiprism
theorem iso_neighbor_card {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (e : G₁ ≃g G₂) (v : α) :
    Nat.card (G₁.neighborSet v) = Nat.card (G₂.neighborSet (e v)) := by
  refine Nat.card_congr ⟨fun w => ⟨e w.1, (e.map_adj_iff).mpr w.2⟩,
    fun w => ⟨e.symm w.1, (e.map_adj_iff).mp (by
      rw [e.apply_symm_apply]
      exact (SimpleGraph.mem_neighborSet _ _ _).mp w.2)⟩,
    fun w => by ext; simp, fun w => by ext; simp⟩

theorem natCard_finset {α : Type*} (S : Finset α) : Nat.card {x // x ∈ S} = S.card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

theorem not_prism (k : ℕ) (hk : k ≥ 3) :
    ¬ Nonempty (G ≃g (SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))) := by
  rintro ⟨e⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  set v := eV (0, 0)
  have hv4 : Nat.card (G.neighborSet v) = 4 := by
    rw [G_card_neighbor, deg_0]
  rw [iso_neighbor_card e v] at hv4
  set p := e v
  let S : Finset (Fin (m + 2) × Fin 2) := {(p.1 - 1, p.2), (p.1 + 1, p.2), (p.1, p.2 + 1)}
  have hsub : ∀ w ∈ ((SimpleGraph.cycleGraph (m + 2)).boxProd (⊤ : SimpleGraph (Fin 2))).neighborSet p,
      w ∈ S := by
    intro w hw
    rw [SimpleGraph.neighborSet_boxProd] at hw
    rcases hw with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
    · rw [SimpleGraph.cycleGraph_neighborSet] at hw1
      rcases hw1 with h | h <;> simp only [S, Finset.mem_insert, Finset.mem_singleton]
      · left; exact Prod.ext h hw2
      · right; left; exact Prod.ext h hw2
    · simp only [S, Finset.mem_insert, Finset.mem_singleton]
      right; right
      have hne : w.2 ≠ p.2 := ((SimpleGraph.top_adj p.2 w.2).mp hw2).symm
      refine Prod.ext hw1 (Fin.ext ?_)
      have hval : (p.2 + 1).val = (p.2.val + (1 : Fin 2).val) % 2 := Fin.val_add p.2 1
      have h1v : (1 : Fin 2).val = 1 := rfl
      have hne' : w.2.val ≠ p.2.val := fun heq => hne (Fin.ext heq)
      change w.2.val = (p.2 + 1).val
      rw [hval, h1v]
      omega
  have hle : Nat.card (((SimpleGraph.cycleGraph (m + 2)).boxProd (⊤ : SimpleGraph (Fin 2))).neighborSet p) ≤
      S.card := by
    have hinj : Function.Injective (fun w : ((SimpleGraph.cycleGraph (m + 2)).boxProd (⊤ : SimpleGraph (Fin 2))).neighborSet p =>
        (⟨w.1, hsub w.1 w.2⟩ : {x // x ∈ S})) := by
      intro a b h
      have h' : a.1 = b.1 := congrArg (fun x : {x // x ∈ S} => x.1) h
      exact Subtype.ext h'
    calc Nat.card _ ≤ Nat.card {x // x ∈ S} := Nat.card_le_card_of_injective _ hinj
      _ = S.card := natCard_finset S
  have hScard : S.card ≤ 3 :=
    le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_le_two))
  omega

theorem not_antiprism (k : ℕ) (hk : k ≥ 3) :
    ¬ Nonempty (G ≃g antiprismGraph k) := by
  rintro ⟨e⟩
  set v := eV (0, 6)
  have hv3 : Nat.card (G.neighborSet v) = 3 := by
    rw [G_card_neighbor, deg_6]
  rw [iso_neighbor_card e v] at hv3
  set a := e v
  have : NeZero (2 * k) := ⟨by omega⟩
  let f1 : Fin (2 * k) := ⟨1, by omega⟩
  let f2 : Fin (2 * k) := ⟨2, by omega⟩
  let S : Finset (Fin (2 * k)) := {a + f1, a + f2, a - f1, a - f2}
  have hf1_ne0 : f1 ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp [f1] at this; omega
  have hf2_ne0 : f2 ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp [f2] at this; omega
  have hadj : ∀ x ∈ S, (antiprismGraph k).Adj a x := by
    intro x hx
    rw [antiprismGraph, SimpleGraph.fromRel_adj]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨?_, Or.inl ?_⟩
      · intro h; exact hf1_ne0 (add_left_cancel (h.symm.trans (add_zero a).symm))
      · rw [add_sub_cancel_left]; exact (by dsimp [f1]; omega)
    · refine ⟨?_, Or.inl ?_⟩
      · intro h; exact hf2_ne0 (add_left_cancel (h.symm.trans (add_zero a).symm))
      · rw [add_sub_cancel_left]
    · refine ⟨?_, Or.inr ?_⟩
      · intro h
        have h' : a - f1 + f1 = a + f1 := congrArg (· + f1) h.symm
        rw [sub_add_cancel] at h'
        exact hf1_ne0 (add_left_cancel (h'.symm.trans (add_zero a).symm))
      · rw [sub_sub_cancel]; exact (by dsimp [f1]; omega)
    · refine ⟨?_, Or.inr ?_⟩
      · intro h
        have h' : a - f2 + f2 = a + f2 := congrArg (· + f2) h.symm
        rw [sub_add_cancel] at h'
        exact hf2_ne0 (add_left_cancel (h'.symm.trans (add_zero a).symm))
      · rw [sub_sub_cancel]
  have fin_sum_lt (n : ℕ) (hn : n < 2 * k) (x y : Fin (2 * k)) (hx : x.val + y.val = n) :
      (x + y).val = n := by
    rw [Fin.val_add, hx, Nat.mod_eq_of_lt hn]
  have hScard : S.card = 4 := by
    have ha12 : a + f1 ≠ a + f2 := by
      intro h
      have := congrArg Fin.val (add_left_cancel h)
      dsimp [f1, f2] at this; omega
    have ha1m1 : a + f1 ≠ a - f1 := by
      intro h
      have h0 : f1 + f1 = 0 := add_left_cancel (by
        have h' := congrArg (· + f1) h
        rw [sub_add_cancel, add_assoc] at h'
        exact h'.trans (add_zero a).symm)
      have hv : (f1 + f1).val = (0 : Fin (2 * k)).val := congrArg Fin.val h0
      rw [fin_sum_lt 2 (by omega) f1 f1 (by dsimp [f1]), Fin.val_zero] at hv
      omega
    have ha1m2 : a + f1 ≠ a - f2 := by
      intro h
      have h0 : f1 + f2 = 0 := add_left_cancel (by
        have h' := congrArg (· + f2) h
        rw [sub_add_cancel, add_assoc] at h'
        exact h'.trans (add_zero a).symm)
      have hv : (f1 + f2).val = (0 : Fin (2 * k)).val := congrArg Fin.val h0
      rw [fin_sum_lt 3 (by omega) f1 f2 (by dsimp [f1, f2]), Fin.val_zero] at hv
      omega
    have ha2m1 : a + f2 ≠ a - f1 := by
      intro h
      have h0 : f2 + f1 = 0 := add_left_cancel (by
        have h' := congrArg (· + f1) h
        rw [sub_add_cancel, add_assoc] at h'
        exact h'.trans (add_zero a).symm)
      have hv : (f2 + f1).val = (0 : Fin (2 * k)).val := congrArg Fin.val h0
      rw [fin_sum_lt 3 (by omega) f2 f1 (by dsimp [f1, f2]), Fin.val_zero] at hv
      omega
    have ha2m2 : a + f2 ≠ a - f2 := by
      intro h
      have h0 : f2 + f2 = 0 := add_left_cancel (by
        have h' := congrArg (· + f2) h
        rw [sub_add_cancel, add_assoc] at h'
        exact h'.trans (add_zero a).symm)
      have hv : (f2 + f2).val = (0 : Fin (2 * k)).val := congrArg Fin.val h0
      rw [fin_sum_lt 4 (by omega) f2 f2 (by dsimp [f2]), Fin.val_zero] at hv
      omega
    have ham12 : a - f1 ≠ a - f2 := by
      intro h
      have h' : f2 = f1 := by
        have h1 := congrArg (· + (f1 + f2)) h
        have ha : a - f1 + (f1 + f2) = a + f2 := by rw [← add_assoc, sub_add_cancel]
        have hb : a - f2 + (f1 + f2) = a + f1 := by rw [add_comm f1 f2, ← add_assoc, sub_add_cancel]
        rw [ha, hb] at h1
        exact add_left_cancel h1
      have hv := congrArg Fin.val h'
      dsimp [f1, f2] at hv; omega
    show ({a + f1, a + f2, a - f1, a - f2} : Finset (Fin (2 * k))).card = 4
    rw [Finset.card_insert_of_notMem (by simp [ha12, ha1m1, ha1m2])]
    rw [Finset.card_insert_of_notMem (by simp [ha2m1, ha2m2])]
    rw [Finset.card_insert_of_notMem (by simp [ham12])]
    simp
  have hle : S.card ≤ Nat.card ((antiprismGraph k).neighborSet a) := by
    have hinj : Function.Injective (fun x : {y // y ∈ S} =>
        (⟨x.1, (SimpleGraph.mem_neighborSet _ _ _).mpr (hadj x.1 x.2)⟩ :
          (antiprismGraph k).neighborSet a)) := by
      intro x y h; exact Subtype.ext (congrArg (fun z : (antiprismGraph k).neighborSet a => z.1) h)
    calc S.card = Nat.card {y // y ∈ S} := (natCard_finset S).symm
      _ ≤ Nat.card ((antiprismGraph k).neighborSet a) := Nat.card_le_card_of_injective _ hinj
  omega

-- Permutations on ZMod 13 × Fin 60 and invariant helper
theorem perm_inv_zpow {α β : Type*} (f : Equiv.Perm α) (g : α → β)
    (hg : ∀ x, g (f x) = g x) (i : ℤ) (x : α) : g ((f ^ i) x) = g x := by
  have hinv : ∀ y, g (f⁻¹ y) = g y := fun y => by
    have := hg (f⁻¹ y)
    simpa using this.symm
  have hnat : ∀ (p : Equiv.Perm α), (∀ y, g (p y) = g y) → ∀ (n : ℕ) (y : α), g ((p ^ n) y) = g y := by
    intro p hp n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [pow_succ, Equiv.Perm.mul_apply, ih, hp]
  cases i with
  | ofNat n => exact hnat f hg n x
  | negSucc n =>
    rw [zpow_negSucc]
    exact hnat f⁻¹ hinv (n + 1) x

theorem perm_pow_eq_iterate {α : Type*} (f : Equiv.Perm α) (n : ℕ) (x : α) :
    (f ^ (n : ℤ)) x = (f^[n]) x := by
  rw [zpow_natCast]
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]

theorem permCongr_zpow {α β : Type*} (e : α ≃ β) (f : Equiv.Perm α) (i : ℤ) :
    (Equiv.permCongr e f) ^ i = Equiv.permCongr e (f ^ i) := by
  have hnat : ∀ (g : Equiv.Perm α) (n : ℕ),
      (Equiv.permCongr e g) ^ n = Equiv.permCongr e (g ^ n) := by
    intro g n
    induction n with
    | zero => ext x; simp
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      ext x; simp [Equiv.Perm.mul_apply]
  cases i with
  | ofNat n => exact hnat f n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    have hinv : (Equiv.permCongr e f)⁻¹ = Equiv.permCongr e f⁻¹ := rfl
    rw [hinv]
    exact hnat f⁻¹ (n + 1)

def rot0 : Equiv.Perm (Fin 60) where
  toFun := infoRot
  invFun := infoRotInv
  left_inv d := (rot_inv_chk d).1
  right_inv d := (rot_inv_chk d).2

def sym0 : Equiv.Perm (Fin 60) where
  toFun := infoSym
  invFun := infoSym
  left_inv d := (sym_chk d).1
  right_inv d := (sym_chk d).1

def rotPerm : Equiv.Perm (ZMod 13 × Fin 60) where
  toFun p := (p.1, rot0 p.2)
  invFun p := (p.1, rot0.symm p.2)
  left_inv p := by simp
  right_inv p := by simp

def symPerm : Equiv.Perm (ZMod 13 × Fin 60) where
  toFun p := (p.1 + infoSh p.2, infoSym p.2)
  invFun p := (p.1 + infoSh p.2, infoSym p.2)
  left_inv p := by
    have hs := sym_chk p.2
    ext <;> simp [hs.1, hs.2.2.2.2]
  right_inv p := by
    have hs := sym_chk p.2
    ext <;> simp [hs.1, hs.2.2.2.2]

noncomputable def rotation : Equiv.Perm G.Dart := Equiv.permCongr dartEquiv rotPerm

theorem sameCycle_permCongr {α β : Type*} (e : α ≃ β) (f : Equiv.Perm α) (x y : β) :
    (Equiv.permCongr e f).SameCycle x y ↔ f.SameCycle (e.symm x) (e.symm y) := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have h := congrArg e.symm hi
    rw [permCongr_zpow] at h
    simpa using h
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [permCongr_zpow]
    simp [hi]

theorem rotPerm_zpow (i : ℤ) (p : ZMod 13 × Fin 60) :
    (rotPerm ^ i) p = (p.1, (rot0 ^ i) p.2) := by
  have h1 : ∀ (q : Equiv.Perm (ZMod 13 × Fin 60)) (r : Equiv.Perm (Fin 60)),
      (∀ x, q x = (x.1, r x.2)) → ∀ n : ℕ, ∀ x, (q ^ n) x = (x.1, (r ^ n) x.2) := by
    intro q r hq n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, hq, ih]
  cases i with
  | ofNat n => exact h1 rotPerm rot0 (fun _ => rfl) n p
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc]
    exact h1 rotPerm⁻¹ rot0⁻¹ (fun _ => rfl) (n + 1) p

theorem rot0_sameCycle_iff (d₁ d₂ : Fin 60) : rot0.SameCycle d₁ d₂ ↔ infoSrc d₁ = infoSrc d₂ := by
  constructor
  · rintro ⟨i, hi⟩
    exact (perm_inv_zpow rot0 infoSrc rot_src_chk i d₁).symm.trans (congrArg infoSrc hi)
  · intro h
    have h1 : rot0.SameCycle (vtxRep (infoSrc d₁)) d₁ :=
      ⟨((infoRotPos d₁).val : ℤ), (perm_pow_eq_iterate rot0 _ _).trans (rot_reach_chk d₁)⟩
    have h2 : rot0.SameCycle (vtxRep (infoSrc d₂)) d₂ :=
      ⟨((infoRotPos d₂).val : ℤ), (perm_pow_eq_iterate rot0 _ _).trans (rot_reach_chk d₂)⟩
    rw [← h] at h2
    exact h1.symm.trans h2

theorem rotation_sameCycle (d e : G.Dart) :
    rotation.SameCycle d e ↔ d.fst = e.fst := by
  rw [rotation, sameCycle_permCongr]
  have hd := dartEquiv.apply_symm_apply d
  have he := dartEquiv.apply_symm_apply e
  have h1 : d.fst = eV ((dartEquiv.symm d).1, infoSrc (dartEquiv.symm d).2) := by
    have h := congrArg (fun x : G.Dart => x.fst) hd.symm
    rw [dartEquiv_apply, dartMap_fst] at h
    exact h
  have h2 : e.fst = eV ((dartEquiv.symm e).1, infoSrc (dartEquiv.symm e).2) := by
    have h := congrArg (fun x : G.Dart => x.fst) he.symm
    rw [dartEquiv_apply, dartMap_fst] at h
    exact h
  rw [h1, h2, eV.injective.eq_iff, Prod.ext_iff]
  constructor
  · rintro ⟨i, hi⟩
    rw [rotPerm_zpow, Prod.ext_iff] at hi
    exact ⟨hi.1, (rot0_sameCycle_iff _ _).mp ⟨i, hi.2⟩⟩
  · rintro ⟨hk, hs⟩
    obtain ⟨i, hi⟩ := (rot0_sameCycle_iff _ _).mpr hs
    exact ⟨i, by rw [rotPerm_zpow, hk, hi]⟩

-- Face successor analysis
def stepPerm : Equiv.Perm (ZMod 13 × Fin 60) := symPerm.trans rotPerm

theorem faceSuccessor_eq :
    faceSuccessor rotation = Equiv.permCongr dartEquiv stepPerm := by
  apply Equiv.ext
  intro d
  change rotation d.symm = dartEquiv (rotPerm (symPerm (dartEquiv.symm d)))
  rw [rotation, Equiv.permCongr_apply]
  congr 2
  apply dartEquiv.injective
  rw [dartEquiv.apply_symm_apply]
  conv_lhs => rw [← dartEquiv.apply_symm_apply d, dartEquiv_apply, dartMap_symm]
  rfl

abbrev OrbitKey := (Fin 14 × ZMod 13) ⊕ Fin 2

def orbitKey (p : ZMod 13 × Fin 60) : OrbitKey :=
  if h : (infoOrb p.2).val < 14 then
    Sum.inl (⟨(infoOrb p.2).val, h⟩, p.1 - infoPot p.2)
  else if (infoOrb p.2).val = 14 then
    Sum.inr 0
  else
    Sum.inr 1

def basePt (k : OrbitKey) : ZMod 13 × Fin 60 :=
  match k with
  | Sum.inl (o, c) => (c, orbRep ⟨o.val, by omega⟩)
  | Sum.inr 0 => (0, orbRep 14)
  | Sum.inr 1 => (0, orbRep 15)

def keyLen (k : OrbitKey) : ℕ :=
  match k with
  | Sum.inl (o, _) => orbLen ⟨o.val, by omega⟩
  | Sum.inr _ => 39

theorem orbitKey_step (p : ZMod 13 × Fin 60) : orbitKey (stepPerm p) = orbitKey p := by
  have horb := step_orb_chk p.2
  change orbitKey (p.1 + infoSh p.2, step0 p.2) = orbitKey p
  unfold orbitKey
  simp only [horb]
  split_ifs with hlt
  · congr 2
    rcases Nat.lt_or_eq_of_le (pos_lt_chk p.2) with hpos | hpos
    · have hp := (step_next_chk p.2).1 hpos
      rw [hp.2]
      ring
    · have hp := (step_next_chk p.2).2 hpos
      have hz := orb_shift_zero (infoOrb p.2) hlt
      rw [hz] at hp
      rw [hp.2.1, sub_zero]
      linear_combination hp.2.2
  all_goals rfl

theorem orbitKey_zpow (i : ℤ) (p : ZMod 13 × Fin 60) :
    orbitKey ((stepPerm ^ i) p) = orbitKey p :=
  perm_inv_zpow stepPerm orbitKey orbitKey_step i p

theorem stepPerm_iter_small (o : Fin 16) (k : ZMod 13) (t : ℕ) (ht : t < orbLen o) :
    (stepPerm^[t]) (k, orbRep o) =
      (k + infoPot ((step0^[t]) (orbRep o)), (step0^[t]) (orbRep o)) ∧
    infoOrb ((step0^[t]) (orbRep o)) = o ∧
    (infoPos ((step0^[t]) (orbRep o))).val = t := by
  induction t with
  | zero =>
    have hrep := orb_rep_chk o
    simp [hrep.1, hrep.2.1, hrep.2.2.1]
  | succ t ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih (Nat.lt_of_succ_lt ht)
    rw [Function.iterate_succ_apply', ih1]
    set d := (step0^[t]) (orbRep o)
    have hlt : (infoPos d).val + 1 < orbLen (infoOrb d) := by rw [ih2, ih3]; exact ht
    have hsn := (step_next_chk d).1 hlt
    have ho := step_orb_chk d
    rw [ih2] at ho
    refine ⟨?_, ?_, ?_⟩
    · change (k + infoPot d + infoSh d, step0 d) =
        (k + infoPot (step0^[t + 1] (orbRep o)), step0^[t + 1] (orbRep o))
      rw [Function.iterate_succ_apply' step0 t]
      change (k + infoPot d + infoSh d, step0 d) = (k + infoPot (step0 d), step0 d)
      rw [hsn.2, add_assoc]
    · rw [Function.iterate_succ_apply' step0 t]
      exact ho
    · simpa [Function.iterate_succ_apply', ih3] using hsn.1

theorem stepPerm_iter_len (o : Fin 16) (k : ZMod 13) :
    (stepPerm^[orbLen o]) (k, orbRep o) = (k + orbShift o, orbRep o) := by
  have hrep := orb_rep_chk o
  have hpos : 0 < orbLen o := by omega
  obtain ⟨t, ht⟩ : ∃ t, orbLen o = t + 1 := ⟨orbLen o - 1, by omega⟩
  rw [ht, Function.iterate_succ_apply']
  obtain ⟨h1, h2, h3⟩ := stepPerm_iter_small o k t (by omega)
  rw [h1]
  set d := (step0^[t]) (orbRep o)
  have heq : (infoPos d).val + 1 = orbLen (infoOrb d) := by rw [h2, h3, ht]
  have hsn := (step_next_chk d).2 heq
  have hstep : step0 d = orbRep o := by
    have := hrep.2.2.2.2.2
    rw [ht, Function.iterate_succ_apply'] at this
    exact this
  change (k + infoPot d + infoSh d, step0 d) = _
  rw [add_assoc, hsn.2.2, h2, hstep]

theorem stepPerm_iter_14_mul (q : ℕ) (k : ZMod 13) :
    (stepPerm^[3 * q]) (k, orbRep 14) = (k + (q : ZMod 13) * 12, orbRep 14) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_add, Nat.mul_one, add_comm (3 * q) 3, Function.iterate_add_apply, ih]
    have h3 := stepPerm_iter_len 14 (k + (q : ZMod 13) * 12)
    rw [orb_len_14, orb_shift_14] at h3
    rw [h3]
    congr 1
    push_cast
    ring

theorem stepPerm_iter_15_mul (q : ℕ) (k : ZMod 13) :
    (stepPerm^[3 * q]) (k, orbRep 15) = (k + (q : ZMod 13) * 1, orbRep 15) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_add, Nat.mul_one, add_comm (3 * q) 3, Function.iterate_add_apply, ih]
    have h3 := stepPerm_iter_len 15 (k + (q : ZMod 13) * 1)
    rw [orb_len_15, orb_shift_15] at h3
    rw [h3]
    congr 1
    push_cast
    ring

theorem orbitKey_basePt (k : OrbitKey) : orbitKey (basePt k) = k := by
  rcases k with ⟨o, c⟩ | b
  · have ho : (o.val : ℕ) < 16 := by omega
    have hrep := orb_rep_chk ⟨o.val, ho⟩
    have h14 : (infoOrb (orbRep ⟨o.val, ho⟩)).val < 14 := by
      rw [hrep.1]
      exact o.isLt
    unfold orbitKey basePt
    dsimp only
    rw [dif_pos h14, hrep.2.2.1, sub_zero]
    have ho1 : (⟨(infoOrb (orbRep ⟨o.val, ho⟩)).val, h14⟩ : Fin 14) = o :=
      Fin.ext (congrArg (Fin.val : Fin 16 → ℕ) hrep.1)
    exact congrArg (fun x => Sum.inl (x, c)) ho1
  · fin_cases b
    · have hrep := orb_rep_chk 14
      have h14 : (infoOrb (orbRep 14)).val = 14 := congrArg Fin.val hrep.1
      unfold orbitKey basePt
      simp [h14]
    · have hrep := orb_rep_chk 15
      have h15 : (infoOrb (orbRep 15)).val = 15 := congrArg Fin.val hrep.1
      unfold orbitKey basePt
      simp [h15]

theorem reach_from_basePt (p : ZMod 13 × Fin 60) :
    ∃ t : Fin (keyLen (orbitKey p)), (stepPerm^[t.val]) (basePt (orbitKey p)) = p := by
  set k := p.1
  set d := p.2
  by_cases hlt : (infoOrb d).val < 14
  · have hk : orbitKey p = Sum.inl (⟨(infoOrb d).val, hlt⟩, k - infoPot d) := by
      simp [orbitKey, hlt, k, d]
    rw [hk]
    refine ⟨⟨(infoPos d).val, pos_lt_chk d⟩, ?_⟩
    dsimp [basePt]
    have hs := (stepPerm_iter_small (infoOrb d) (k - infoPot d) (infoPos d).val (pos_lt_chk d)).1
    have hr := step_reach_chk d
    change (stepPerm^[(infoPos d).val]) (k - infoPot d, orbRep (infoOrb d)) = (k, d)
    rw [hs, hr]
    ext <;> simp [sub_add_cancel]
  · have h1415 : (infoOrb d).val = 14 ∨ (infoOrb d).val = 15 := by omega
    rcases h1415 with h14 | h15
    · have hoid : infoOrb d = 14 := Fin.ext h14
      have hk : orbitKey p = Sum.inr 0 := by simp [orbitKey, h14, d]
      rw [hk]
      set q := ((k - infoPot d) * 12).val
      set r := (infoPos d).val
      have hq : q < 13 := ZMod.val_lt _
      have hr : r < 3 := by simpa [hoid, orb_len_14] using pos_lt_chk d
      refine ⟨⟨3 * q + r, by dsimp [keyLen]; omega⟩, ?_⟩
      dsimp [basePt]
      rw [add_comm, Function.iterate_add_apply, stepPerm_iter_14_mul]
      have hs := (stepPerm_iter_small 14 (0 + (q : ZMod 13) * 12) r (by rw [orb_len_14]; exact hr)).1
      have hreach : (step0^[r]) (orbRep 14) = d := by simpa [r, hoid] using step_reach_chk d
      rw [hs, hreach]
      ext
      · dsimp
        have hq' : (q : ZMod 13) = (k - infoPot d) * 12 := ZMod.natCast_zmod_val _
        rw [zero_add, hq']
        have h12 : (12 : ZMod 13) * 12 = 1 := by decide
        calc (k - infoPot d) * 12 * 12 + infoPot d
          _ = (k - infoPot d) * (12 * 12) + infoPot d := by ring
          _ = (k - infoPot d) * 1 + infoPot d := by rw [h12]
          _ = k := by ring
      · rfl
    · have hoid : infoOrb d = 15 := Fin.ext h15
      have hk : orbitKey p = Sum.inr 1 := by simp [orbitKey, h15, d]
      rw [hk]
      set q := (k - infoPot d).val
      set r := (infoPos d).val
      have hq : q < 13 := ZMod.val_lt _
      have hr : r < 3 := by simpa [hoid, orb_len_15] using pos_lt_chk d
      refine ⟨⟨3 * q + r, by dsimp [keyLen]; omega⟩, ?_⟩
      dsimp [basePt]
      rw [add_comm, Function.iterate_add_apply, stepPerm_iter_15_mul]
      have hs := (stepPerm_iter_small 15 (0 + (q : ZMod 13) * 1) r (by rw [orb_len_15]; exact hr)).1
      have hreach : (step0^[r]) (orbRep 15) = d := by simpa [r, hoid] using step_reach_chk d
      rw [hs, hreach]
      ext
      · dsimp
        have hq' : (q : ZMod 13) = k - infoPot d := ZMod.natCast_zmod_val _
        rw [zero_add, hq']
        ring
      · rfl

theorem basePt_iter_inj (k : OrbitKey) :
    Function.Injective (fun t : Fin (keyLen k) => (stepPerm^[t.val]) (basePt k)) := by
  intro t₁ t₂ h
  rcases k with ⟨o, c⟩ | b
  · have ho : (o.val : ℕ) < 16 := by omega
    have h1 := stepPerm_iter_small ⟨o.val, ho⟩ c t₁.val t₁.isLt
    have h2 := stepPerm_iter_small ⟨o.val, ho⟩ c t₂.val t₂.isLt
    change (stepPerm^[t₁.val]) (c, orbRep ⟨o.val, ho⟩) =
      (stepPerm^[t₂.val]) (c, orbRep ⟨o.val, ho⟩) at h
    rw [h1.1, h2.1] at h
    have hd : (step0^[t₁.val]) (orbRep ⟨o.val, ho⟩) =
        (step0^[t₂.val]) (orbRep ⟨o.val, ho⟩) := (Prod.ext_iff.mp h).2
    have hp := congrArg (fun x => (infoPos x).val) hd
    rw [h1.2.2, h2.2.2] at hp
    exact Fin.ext hp
  · fin_cases b
    · set q₁ := t₁.val / 3
      set r₁ := t₁.val % 3
      set q₂ := t₂.val / 3
      set r₂ := t₂.val % 3
      have ht₁ : t₁.val = r₁ + 3 * q₁ := by omega
      have ht₂ : t₂.val = r₂ + 3 * q₂ := by omega
      have hr₁ : r₁ < 3 := Nat.mod_lt _ (by decide)
      have hr₂ : r₂ < 3 := Nat.mod_lt _ (by decide)
      have hq₁ : q₁ < 13 := by have := t₁.isLt; dsimp [keyLen] at this; omega
      have hq₂ : q₂ < 13 := by have := t₂.isLt; dsimp [keyLen] at this; omega
      change (stepPerm^[t₁.val]) (0, orbRep 14) = (stepPerm^[t₂.val]) (0, orbRep 14) at h
      rw [ht₁, ht₂, Function.iterate_add_apply, Function.iterate_add_apply,
        stepPerm_iter_14_mul, stepPerm_iter_14_mul] at h
      have hs₁ := stepPerm_iter_small 14 (0 + (q₁ : ZMod 13) * 12) r₁ (by rw [orb_len_14]; exact hr₁)
      have hs₂ := stepPerm_iter_small 14 (0 + (q₂ : ZMod 13) * 12) r₂ (by rw [orb_len_14]; exact hr₂)
      rw [hs₁.1, hs₂.1] at h
      have hp := congrArg (fun x => (infoPos x).val) (Prod.ext_iff.mp h).2
      rw [hs₁.2.2, hs₂.2.2] at hp
      have hfst : (0 + (q₁ : ZMod 13) * 12 + infoPot ((step0^[r₁]) (orbRep 14))) =
          (0 + (q₂ : ZMod 13) * 12 + infoPot ((step0^[r₂]) (orbRep 14))) := (Prod.ext_iff.mp h).1
      rw [← hp, zero_add, zero_add] at hfst
      have hqfin : (q₁ : ZMod 13) * 12 = (q₂ : ZMod 13) * 12 := add_right_cancel hfst
      have hqfin' : (q₁ : ZMod 13) = (q₂ : ZMod 13) := by
        have := congrArg (· * (12 : ZMod 13)) hqfin
        have h12 : (12 : ZMod 13) * 12 = 1 := by decide
        simpa [mul_assoc, h12] using this
      have hqeq : q₁ = q₂ := by
        have := congrArg ZMod.val hqfin'
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hq₁, Nat.mod_eq_of_lt hq₂] using this
      exact Fin.ext (by omega)
    · set q₁ := t₁.val / 3
      set r₁ := t₁.val % 3
      set q₂ := t₂.val / 3
      set r₂ := t₂.val % 3
      have ht₁ : t₁.val = r₁ + 3 * q₁ := by omega
      have ht₂ : t₂.val = r₂ + 3 * q₂ := by omega
      have hr₁ : r₁ < 3 := Nat.mod_lt _ (by decide)
      have hr₂ : r₂ < 3 := Nat.mod_lt _ (by decide)
      have hq₁ : q₁ < 13 := by have := t₁.isLt; dsimp [keyLen] at this; omega
      have hq₂ : q₂ < 13 := by have := t₂.isLt; dsimp [keyLen] at this; omega
      change (stepPerm^[t₁.val]) (0, orbRep 15) = (stepPerm^[t₂.val]) (0, orbRep 15) at h
      rw [ht₁, ht₂, Function.iterate_add_apply, Function.iterate_add_apply,
        stepPerm_iter_15_mul, stepPerm_iter_15_mul] at h
      have hs₁ := stepPerm_iter_small 15 (0 + (q₁ : ZMod 13) * 1) r₁ (by rw [orb_len_15]; exact hr₁)
      have hs₂ := stepPerm_iter_small 15 (0 + (q₂ : ZMod 13) * 1) r₂ (by rw [orb_len_15]; exact hr₂)
      rw [hs₁.1, hs₂.1] at h
      have hp := congrArg (fun x => (infoPos x).val) (Prod.ext_iff.mp h).2
      rw [hs₁.2.2, hs₂.2.2] at hp
      have hfst : (0 + (q₁ : ZMod 13) * 1 + infoPot ((step0^[r₁]) (orbRep 15))) =
          (0 + (q₂ : ZMod 13) * 1 + infoPot ((step0^[r₂]) (orbRep 15))) := (Prod.ext_iff.mp h).1
      rw [← hp, zero_add, zero_add, mul_one, mul_one] at hfst
      have hqfin : (q₁ : ZMod 13) = (q₂ : ZMod 13) := add_right_cancel hfst
      have hqeq : q₁ = q₂ := by
        have := congrArg ZMod.val hqfin
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hq₁, Nat.mod_eq_of_lt hq₂] using this
      exact Fin.ext (by omega)

theorem stepPerm_sameCycle_iff (p₁ p₂ : ZMod 13 × Fin 60) :
    stepPerm.SameCycle p₁ p₂ ↔ orbitKey p₁ = orbitKey p₂ := by
  constructor
  · rintro ⟨i, hi⟩
    rw [← hi, orbitKey_zpow]
  · intro hk
    obtain ⟨t₁, ht₁⟩ := reach_from_basePt p₁
    obtain ⟨t₂, ht₂⟩ := reach_from_basePt p₂
    have h1 : stepPerm.SameCycle (basePt (orbitKey p₁)) p₁ :=
      ⟨(t₁.val : ℤ), (perm_pow_eq_iterate stepPerm _ _).trans ht₁⟩
    have h2 : stepPerm.SameCycle (basePt (orbitKey p₂)) p₂ :=
      ⟨(t₂.val : ℤ), (perm_pow_eq_iterate stepPerm _ _).trans ht₂⟩
    rw [hk] at h1
    exact h1.symm.trans h2

noncomputable def faceQuotEquiv : Quot (faceSuccessor rotation).SameCycle ≃ OrbitKey where
  toFun := Quot.lift (fun d => orbitKey (dartEquiv.symm d)) (fun d₁ d₂ h => by
    rw [faceSuccessor_eq, sameCycle_permCongr, stepPerm_sameCycle_iff] at h
    exact h)
  invFun k := Quot.mk _ (dartEquiv (basePt k))
  left_inv q := by
    induction q using Quot.inductionOn with
    | h d =>
      apply Quot.sound
      have h' : stepPerm.SameCycle (dartEquiv.symm (dartEquiv (basePt (orbitKey (dartEquiv.symm d)))))
          (dartEquiv.symm d) := by
        rw [stepPerm_sameCycle_iff, dartEquiv.symm_apply_apply, orbitKey_basePt]
      exact (congrArg (fun p : Equiv.Perm G.Dart => p.SameCycle _ d) faceSuccessor_eq).mpr
        ((sameCycle_permCongr dartEquiv stepPerm _ _).mpr h')
  right_inv k := by
    dsimp only
    rw [dartEquiv.symm_apply_apply, orbitKey_basePt]

theorem face_count : Nat.card (Quot (faceSuccessor rotation).SameCycle) = 184 := by
  rw [Nat.card_congr faceQuotEquiv]
  simp [OrbitKey]

noncomputable def faceCycleEquiv (d : G.Dart) :
    {e : G.Dart // (faceSuccessor rotation).SameCycle d e} ≃ Fin (keyLen (orbitKey (dartEquiv.symm d))) := by
  set k := orbitKey (dartEquiv.symm d)
  refine Equiv.symm (Equiv.ofBijective (fun t => ⟨dartEquiv ((stepPerm^[t.val]) (basePt k)), ?_⟩) ⟨?_, ?_⟩)
  · rw [faceSuccessor_eq, sameCycle_permCongr, stepPerm_sameCycle_iff, dartEquiv.symm_apply_apply]
    have hk : orbitKey ((stepPerm^[t.val]) (basePt k)) = orbitKey (basePt k) := by
      have := orbitKey_zpow (t.val : ℤ) (basePt k)
      rw [perm_pow_eq_iterate] at this
      exact this
    rw [hk, orbitKey_basePt]
  · intro t₁ t₂ h
    have h1 : dartEquiv ((stepPerm^[t₁.val]) (basePt k)) = dartEquiv ((stepPerm^[t₂.val]) (basePt k)) :=
      congrArg Subtype.val h
    exact basePt_iter_inj k (dartEquiv.injective h1)
  · intro e
    have he : stepPerm.SameCycle (dartEquiv.symm d) (dartEquiv.symm e.1) :=
      (sameCycle_permCongr dartEquiv stepPerm _ _).mp
        ((congrArg (fun p : Equiv.Perm G.Dart => p.SameCycle d e.1) faceSuccessor_eq).mp e.2)
    rw [stepPerm_sameCycle_iff] at he
    obtain ⟨t, ht⟩ := reach_from_basePt (dartEquiv.symm e.1)
    have hklen : keyLen (orbitKey (dartEquiv.symm e.1)) = keyLen k := congrArg keyLen he.symm
    have hbase : basePt (orbitKey (dartEquiv.symm e.1)) = basePt k := congrArg basePt he.symm
    have ht' : (stepPerm^[t.val]) (basePt k) = dartEquiv.symm e.1 := by
      rw [← hbase]; exact ht
    refine ⟨⟨t.val, hklen ▸ t.isLt⟩, Subtype.ext ?_⟩
    change dartEquiv ((stepPerm^[t.val]) (basePt k)) = e.1
    rw [ht', dartEquiv.apply_symm_apply]

theorem faceSize0_eq (k : ZMod 13) (d0 : Fin 60) :
    faceSize rotation (dartMap (k, d0)) = faceSize0 d0 := by
  unfold faceSize
  rw [Nat.card_congr (faceCycleEquiv (dartMap (k, d0))), Nat.card_fin]
  have hsym : dartEquiv.symm (dartMap (k, d0)) = (k, d0) := dartEquiv.symm_apply_apply (k, d0)
  rw [hsym]
  unfold keyLen orbitKey faceSize0
  split_ifs with h1 <;> simp

theorem faceSize_ge_three (d : G.Dart) : 3 ≤ faceSize rotation d := by
  have hd : d = dartMap (dartEquiv.symm d) := (dartEquiv.apply_symm_apply d).symm
  rw [hd, faceSize0_eq]
  unfold faceSize0
  split_ifs
  · exact (orb_rep_chk _).2.2.2.1
  · decide

-- Edge count
noncomputable def edgeSetEquiv : (ZMod 13 × Fin 30) ≃ G.edgeSet := by
  refine Equiv.ofBijective (fun p =>
    ⟨(dartMap (p.1, edgeRep p.2)).edge,
      (G.mem_edgeSet).mpr (dartMap (p.1, edgeRep p.2)).adj⟩) ⟨?_, ?_⟩
  · intro p₁ p₂ h
    have he : (dartMap (p₁.1, edgeRep p₁.2)).edge = (dartMap (p₂.1, edgeRep p₂.2)).edge :=
      congrArg (fun x : G.edgeSet => x.1) h
    rcases (SimpleGraph.dart_edge_eq_iff _ _).mp he with h1 | h1
    · have hp := dartEquiv.injective (by simpa using h1)
      have hk := (Prod.ext_iff.mp hp).1
      have hd := (Prod.ext_iff.mp hp).2
      dsimp only at hk hd
      have he1 := (edge_rep_chk p₁.2).1
      have he2 := (edge_rep_chk p₂.2).1
      exact Prod.ext hk (by rw [← he1, ← he2, hd])
    · rw [dartMap_symm] at h1
      have hp := dartEquiv.injective (by simpa using h1)
      have hd : edgeRep p₁.2 = infoSym (edgeRep p₂.2) := (Prod.ext_iff.mp hp).2
      have hlt1 := (edge_rep_chk p₁.2).2
      have hlt2 := (edge_rep_chk p₂.2).2
      have hss := (sym_chk (edgeRep p₂.2)).1
      rw [hd, hss] at hlt1
      omega
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h u v =>
      have hadj : G.Adj u v := (G.mem_edgeSet).mp he
      set d : G.Dart := ⟨(u, v), hadj⟩
      obtain ⟨p, hp⟩ : ∃ p, dartMap p = d := ⟨dartEquiv.symm d, dartEquiv.apply_symm_apply d⟩
      rcases edge_cov_chk p.2 with hcov | hcov
      · refine ⟨(p.1, infoEdge p.2), Subtype.ext ?_⟩
        have hdm : dartMap (p.1, edgeRep (infoEdge p.2)) = d := by rw [← hcov]; exact hp
        exact congrArg SimpleGraph.Dart.edge hdm
      · refine ⟨(p.1 + infoSh p.2, infoEdge p.2), Subtype.ext ?_⟩
        have hdm : dartMap (p.1 + infoSh p.2, edgeRep (infoEdge p.2)) = d.symm := by
          have hs := dartMap_symm p
          rw [hp] at hs
          have hsym2 : infoSym p.2 = edgeRep (infoEdge p.2) :=
            (congrArg infoSym hcov).trans (sym_chk _).1
          rw [← hsym2]
          exact hs.symm
        have heq := congrArg SimpleGraph.Dart.edge hdm
        exact heq.trans (by dsimp [d, SimpleGraph.Dart.edge]; exact Sym2.eq_swap)

theorem edge_count : Nat.card G.edgeSet = 390 := by
  rw [← Nat.card_congr edgeSetEquiv]
  simp

-- Curvature positivity
noncomputable def curv0 (i : Fin 16) : ℚ :=
  1 - (deg0 i : ℚ) / 2 +
    ∑ d0 ∈ Finset.univ.filter (fun d0 : Fin 60 => infoSrc d0 = i), (faceSize0 d0 : ℚ)⁻¹

theorem curv0_pos (i : Fin 16) : 0 < curv0 i := by
  unfold curv0
  have hsum : ∑ d0 ∈ Finset.univ.filter (fun d0 : Fin 60 => infoSrc d0 = i), (faceSize0 d0 : ℚ)⁻¹ =
      (∑ d0 : Fin 60, if infoSrc d0 = i then (curvTerm0 d0 : ℚ) else 0) / 2730 := by
    rw [Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun d0 _ => ?_
    split_ifs
    · have hm : (curvTerm0 d0 : ℚ) * (faceSize0 d0 : ℚ) = 2730 := by exact_mod_cast curvTerm0_mul d0
      have hpos : (faceSize0 d0 : ℚ) ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at hm
        norm_num at hm
      rw [eq_comm, div_eq_iff (by norm_num), inv_mul_eq_div, eq_div_iff hpos]
      linarith
    · simp
  rw [hsum]
  have hnat : ((2730 * deg0 i : ℕ) : ℚ) <
      ((2 * (2730 + ∑ d0 : Fin 60, if infoSrc d0 = i then curvTerm0 d0 else 0) : ℕ) : ℚ) :=
    Nat.cast_lt.mpr (curv_nat_pos i)
  push_cast at hnat
  linarith

theorem sum_equiv_abstract {α β : Type*} [Fintype α] {inst : Fintype β} (e : α ≃ β) (f : β → ℚ) :
    @Finset.sum β ℚ _ (@Finset.univ β inst) f = ∑ a : α, f (e a) :=
  (Finset.sum_equiv e (s := Finset.univ) (t := @Finset.univ β inst)
    (fun a => ⟨fun _ => @Finset.mem_univ β inst (e a), fun _ => Finset.mem_univ a⟩)
    (fun _ _ => rfl)).symm

theorem curvature_eq (k : ZMod 13) (i : Fin 16) :
    curvature rotation (eV (k, i)) = curv0 i := by
  classical
  unfold curvature curv0
  rw [G_card_neighbor]
  refine congrArg (1 - (deg0 i : ℚ) / 2 + ·) ?_
  rw [Finset.sum_filter, Finset.sum_filter, sum_equiv_abstract dartEquiv, Fintype.sum_prod_type]
  have hsplit : ∀ (k' : ZMod 13) (d0 : Fin 60),
      (if (dartEquiv (k', d0)).fst = eV (k, i) then (faceSize rotation (dartEquiv (k', d0)) : ℚ)⁻¹ else 0) =
      if k' = k then (if infoSrc d0 = i then (faceSize0 d0 : ℚ)⁻¹ else 0) else 0 := by
    intro k' d0
    have hfst : ((dartMap (k', d0)).fst = eV (k, i)) ↔ (k' = k ∧ infoSrc d0 = i) := by
      rw [dartMap_fst, eV.injective.eq_iff, Prod.ext_iff]
    simp only [dartEquiv_apply]
    simp only [hfst, faceSize0_eq]
    by_cases hk : k' = k <;> by_cases hs : infoSrc d0 = i <;> simp [hk, hs]
  simp_rw [hsplit]
  refine (Finset.sum_eq_single k (fun k' _ hk' => ?_) (fun hk => absurd (Finset.mem_univ k) hk)).trans ?_
  · simp [hk']
  · simp

theorem main_H1 : IsPCC G := by
  refine ⟨G_connected, G_min_deg, ?_, rotation, rotation_sameCycle, ?_, faceSize_ge_three, ?_⟩
  · intro k hk
    exact ⟨not_prism k hk, not_antiprism k hk⟩
  · rw [face_count, edge_count]
  · intro v
    have hv : v = eV (eV.symm v) := (eV.apply_symm_apply v).symm
    rw [hv, curvature_eq]
    exact curv0_pos _

end OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R1.H1Proof

theorem OMA.solution :
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R1.H1 :=
  ⟨OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R1.H1Proof.G,
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R1.H1Proof.main_H1⟩

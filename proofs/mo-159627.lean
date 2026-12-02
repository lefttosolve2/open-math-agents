import OMAStatements.S_mo_159627
import Mathlib

namespace P159627
open SimpleGraph OMA.S_mo_159627

section Gen
variable {W : Type} {G : SimpleGraph W}

lemma dart_eq {d e : G.Dart} (h : d.toProd = e.toProd) : d = e := by
  rcases d with ⟨p, hp⟩
  rcases e with ⟨q, hq⟩
  cases h
  rfl

def rotSt (nx : W → W → W) (p : W × W) : W × W := (p.1, nx p.1 p.2)
def faceSt (nx : W → W → W) (p : W × W) : W × W := (p.2, nx p.2 p.1)

def rotP (G : SimpleGraph W) (nx pv : W → W → W) (hn : ∀ u v, G.Adj u v → G.Adj u (nx u v))
    (hp : ∀ u v, G.Adj u v → G.Adj u (pv u v))
    (hnp : ∀ u v, G.Adj u v → pv u (nx u v) = v)
    (hpn : ∀ u v, G.Adj u v → nx u (pv u v) = v) : Equiv.Perm G.Dart where
  toFun d := ⟨(d.fst, nx d.fst d.snd), hn _ _ d.adj⟩
  invFun d := ⟨(d.fst, pv d.fst d.snd), hp _ _ d.adj⟩
  left_inv d := dart_eq (Prod.ext rfl (hnp _ _ d.adj))
  right_inv d := dart_eq (Prod.ext rfl (hpn _ _ d.adj))

lemma pow_toProd (f : Equiv.Perm G.Dart) (st : W × W → W × W)
    (hf : ∀ d, (f d).toProd = st d.toProd) (k : ℕ) (d : G.Dart) :
    ((f ^ k) d).toProd = st^[k] d.toProd := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hf, ih, Function.iterate_succ_apply']

lemma inv_zpow {α β : Type*} (f : Equiv.Perm α) (φ : α → β) (h : ∀ x, φ (f x) = φ x) (i : ℤ) :
    ∀ x, φ ((f ^ i) x) = φ x := by
  refine Int.induction_on i ?_ ?_ ?_
  · intro x; simp
  · intro n ih x
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, h]
  · intro n ih x
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    have := h (f⁻¹ x)
    rw [show f (f⁻¹ x) = x from by simp] at this
    exact this.symm

lemma isRot (σ : Equiv.Perm G.Dart) (nx : W → W → W) (hσ : ∀ d, (σ d).toProd = rotSt nx d.toProd)
    (hcyc : ∀ u v w, G.Adj u v → G.Adj u w → ∃ k, (rotSt nx)^[k] (u, v) = (u, w)) :
    IsRotation G σ := by
  intro d d'
  constructor
  · intro hs
    change ∃ i : ℤ, (σ ^ i) d = d' at hs
    obtain ⟨i, hi⟩ := hs
    rw [← hi]
    exact (inv_zpow σ (fun e => e.fst) (fun e => (congrArg Prod.fst (hσ e)).trans rfl) i d).symm
  · intro h
    obtain ⟨k, hk⟩ := hcyc d.fst d.snd d'.snd d.adj (by rw [h]; exact d'.adj)
    refine ⟨k, ?_⟩
    rw [zpow_natCast]
    apply dart_eq
    rw [pow_toProd σ _ hσ k d]
    exact hk.trans (by rw [h])

lemma faces_eq (f : Equiv.Perm G.Dart) (st : W × W → W × W)
    (hf : ∀ d, (f d).toProd = st d.toProd) (m : ℕ) (col : W × W → Fin m)
    (hcol : ∀ d : G.Dart, col (st d.toProd) = col d.toProd)
    (rep : Fin m → G.Dart) (hrc : ∀ i, col (rep i).toProd = i)
    (hreach : ∀ d : G.Dart, ∃ k, st^[k] (rep (col d.toProd)).toProd = d.toProd) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) = m := by
  have hφ : ∀ d, col (f d).toProd = col d.toProd := fun d => by rw [hf]; exact hcol d
  have hsc : ∀ d : G.Dart, Equiv.Perm.SameCycle f (rep (col d.toProd)) d := by
    intro d
    obtain ⟨k, hk⟩ := hreach d
    exact ⟨k, by rw [zpow_natCast]; exact dart_eq (by rw [pow_toProd f st hf]; exact hk)⟩
  let F : Quotient (Equiv.Perm.SameCycle.setoid f) → Fin m :=
    Quotient.lift (fun d => col d.toProd) (fun a b h => by
      change ∃ i : ℤ, (f ^ i) a = b at h
      obtain ⟨i, hi⟩ := h
      rw [← hi]; exact (inv_zpow f (fun d => col d.toProd) hφ i a).symm)
  have hb : Function.Bijective F := by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y (fun a b hab => ?_)
      have hab' : col a.toProd = col b.toProd := hab
      apply Quotient.sound
      have hb' : Equiv.Perm.SameCycle f (rep (col a.toProd)) b := by rw [hab']; exact hsc b
      exact (hsc a).symm.trans hb'
    · intro i
      exact ⟨Quotient.mk _ (rep i), hrc i⟩
  rw [Nat.card_congr (Equiv.ofBijective F hb), Nat.card_eq_fintype_card, Fintype.card_fin]

lemma card_quot_le {α : Type*} [Fintype α] (f : Equiv.Perm α) (k : ℕ)
    (h : ∀ x, ∀ j, 0 < j → j < k → (f ^ j) x ≠ x) :
    k * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) ≤ Fintype.card α := by
  classical
  have hd : ∀ x i j, i < j → j < k → (f ^ i) x ≠ (f ^ j) x := by
    intro x i j hij hjk heq
    apply h ((f ^ i) x) (j - i) (by omega) (by omega)
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hij.le, heq]
  let q : α → Quotient (Equiv.Perm.SameCycle.setoid f) := fun x => Quotient.mk _ x
  have key : ∀ y, k ≤ (Finset.univ.filter (fun x => q x = y)).card := by
    intro y
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    have hinj : Set.InjOn (fun i => (f ^ i) x) (Finset.range k : Set ℕ) := by
      intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      rcases lt_trichotomy i j with c | c | c
      · exact absurd hij (hd x i j c hj)
      · exact c
      · exact absurd hij.symm (hd x j i c hi)
    calc k = ((Finset.range k).image (fun i => (f ^ i) x)).card := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      _ ≤ _ := by
          apply Finset.card_le_card
          intro z hz
          simp only [Finset.mem_image, Finset.mem_range] at hz
          obtain ⟨i, _, rfl⟩ := hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply Quotient.sound
          exact (show Equiv.Perm.SameCycle f x ((f ^ i) x) from ⟨i, by rw [zpow_natCast]⟩).symm
  calc k * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f))
      = ∑ _y : Quotient (Equiv.Perm.SameCycle.setoid f), k := by
        simp [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, mul_comm]
    _ ≤ ∑ y, (Finset.univ.filter (fun x => q x = y)).card := Finset.sum_le_sum (fun y _ => key y)
    _ = Fintype.card α := by
        rw [← Finset.card_univ]
        exact (Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (q x))).symm

lemma rot_fst (σ : Equiv.Perm G.Dart) (hr : IsRotation G σ) (d : G.Dart) : (σ d).fst = d.fst :=
  ((hr d (σ d)).1 ⟨1, by rw [zpow_one]⟩).symm

lemma face_fst (σ : Equiv.Perm G.Dart) (hr : IsRotation G σ) (d : G.Dart) :
    (facePerm G σ d).fst = d.snd := rot_fst σ hr d.symm

lemma face_ne1 (σ : Equiv.Perm G.Dart) (hr : IsRotation G σ) (d : G.Dart) :
    facePerm G σ d ≠ d := by
  intro h
  have := face_fst σ hr d
  rw [h] at this
  exact G.ne_of_adj d.adj this

lemma face_ne2 (σ : Equiv.Perm G.Dart) (hr : IsRotation G σ)
    (hdeg : ∀ v u, G.Adj v u → ∃ w, G.Adj v w ∧ w ≠ u) (d : G.Dart) :
    facePerm G σ (facePerm G σ d) ≠ d := by
  intro h
  have h1 : (facePerm G σ d).fst = d.snd := face_fst σ hr d
  have h2 : d.fst = (facePerm G σ d).snd := by
    have := face_fst σ hr (facePerm G σ d); rw [h] at this; exact this
  have h3 : facePerm G σ d = d.symm := dart_eq (Prod.ext h1 h2.symm)
  have hfix : σ d.symm = d.symm := h3
  obtain ⟨w, hw, hwne⟩ := hdeg d.snd d.fst d.adj.symm
  let x : G.Dart := ⟨(d.snd, w), hw⟩
  obtain ⟨i, hi⟩ := (hr d.symm x).2 rfl
  rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix i] at hi
  have := congrArg (fun e : G.Dart => e.toProd.2) hi
  exact hwne this.symm

lemma face_ne3 (σ : Equiv.Perm G.Dart) (hr : IsRotation G σ) (χ : W → Bool)
    (hχ : ∀ u v, G.Adj u v → χ u ≠ χ v) (d : G.Dart) :
    facePerm G σ (facePerm G σ (facePerm G σ d)) ≠ d := by
  intro h
  have a1 := hχ _ _ d.adj
  have a2 := hχ _ _ (facePerm G σ d).adj
  have a3 := hχ _ _ (facePerm G σ (facePerm G σ d)).adj
  have a4 : (facePerm G σ (facePerm G σ d)).snd = d.fst := by
    rw [← face_fst σ hr (facePerm G σ (facePerm G σ d)), h]
  rw [face_fst σ hr d] at a2
  rw [face_fst σ hr (facePerm G σ d), a4] at a3
  revert a1 a2 a3
  generalize χ d.fst = a
  generalize χ d.snd = b
  generalize χ (facePerm G σ d).snd = c
  revert a b c
  decide

lemma faceK3 (σ : Equiv.Perm G.Dart) (hr : IsRotation G σ)
    (hdeg : ∀ v u, G.Adj v u → ∃ w, G.Adj v w ∧ w ≠ u) :
    ∀ y j, 0 < j → j < 3 → ((facePerm G σ) ^ j) y ≠ y := by
  intro y j h0 h3
  interval_cases j
  · rw [pow_one]; exact face_ne1 σ hr y
  · rw [pow_two, Equiv.Perm.mul_apply]; exact face_ne2 σ hr hdeg y

lemma faceK4 (σ : Equiv.Perm G.Dart) (hr : IsRotation G σ)
    (hdeg : ∀ v u, G.Adj v u → ∃ w, G.Adj v w ∧ w ≠ u) (χ : W → Bool)
    (hχ : ∀ u v, G.Adj u v → χ u ≠ χ v) :
    ∀ y j, 0 < j → j < 4 → ((facePerm G σ) ^ j) y ≠ y := by
  intro y j h0 h3
  interval_cases j
  · rw [pow_one]; exact face_ne1 σ hr y
  · rw [pow_two, Equiv.Perm.mul_apply]; exact face_ne2 σ hr hdeg y
  · rw [pow_succ, pow_two, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact face_ne3 σ hr χ hχ y

lemma numFaces_eq (hiso : ∀ v, ∃ w, G.Adj v w) (σ : Equiv.Perm G.Dart) :
    numFaces G σ = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm G σ))) := by
  unfold numFaces
  have hs : {v : W | ∀ w : W, ¬ G.Adj v w} = ∅ := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    exact hiso v
  rw [hs, Set.ncard_empty, add_zero]

lemma ncard_edge [Fintype W] [DecidableEq W] [DecidableRel G.Adj] :
    G.edgeSet.ncard * 2 = Fintype.card G.Dart := by
  rw [G.dart_card_eq_twice_card_edges, ← G.coe_edgeFinset, Set.ncard_coe_finset, mul_comm]

lemma card_dart [Fintype W] [DecidableEq W] [DecidableRel G.Adj] :
    Fintype.card G.Dart = (Finset.univ.filter (fun p : W × W => G.Adj p.1 p.2)).card := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun d => ⟨d.toProd, d.adj⟩, invFun := fun p => ⟨p.1, p.2⟩,
      left_inv := fun d => rfl, right_inv := fun p => rfl }

lemma cc_one (r : W) (h : ∀ u, u = r ∨ G.Adj r u ∨ ∃ w, G.Adj r w ∧ G.Adj w u) :
    Nat.card G.ConnectedComponent = 1 := by
  have hr : ∀ u, G.Reachable r u := by
    intro u
    rcases h u with h1 | h1 | ⟨w, h1, h2⟩
    · subst h1; exact Reachable.refl _
    · exact h1.reachable
    · exact h1.reachable.trans h2.reachable
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨G.connectedComponentMk r⟩⟩
  refine ConnectedComponent.ind (fun u => ?_) a
  refine ConnectedComponent.ind (fun v => ?_) b
  exact ConnectedComponent.sound ((hr u).symm.trans (hr v))

lemma genus_le [Fintype W] (σ : Equiv.Perm G.Dart) (hr : IsRotation G σ)
    (hiso : ∀ v, ∃ w, G.Adj v w) (F E c a g : ℕ)
    (hF : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm G σ))) = F)
    (hE : G.edgeSet.ncard = E) (hc : Nat.card G.ConnectedComponent = c) (hV : Nat.card W = a)
    (h : (a : ℤ) - E + F = 2 * c - 2 * g) : genus G ≤ g := by
  unfold genus
  apply Nat.sInf_le
  refine ⟨σ, hr, ?_⟩
  rw [numFaces_eq hiso, hF, hE, hc, hV]
  exact h

lemma genus_pos [Fintype W] [DecidableEq W] [DecidableRel G.Adj] (r : W) (k a b : ℕ)
    (hV : Nat.card W = a) (hE : G.edgeSet.ncard = b) (hD : Fintype.card G.Dart = 2 * b)
    (hiso : ∀ v, ∃ w, G.Adj v w)
    (hk : ∀ σ, IsRotation G σ → ∀ y j, 0 < j → j < k → ((facePerm G σ) ^ j) y ≠ y)
    (hnum : ∀ F : ℕ, k * F ≤ 2 * b → (a : ℤ) - b + F ≤ 1)
    (σ0 : Equiv.Perm G.Dart) (hr0 : IsRotation G σ0) (F0 c0 g0 : ℕ)
    (hF0 : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm G σ0))) = F0)
    (hc0 : Nat.card G.ConnectedComponent = c0)
    (h0 : (a : ℤ) - b + F0 = 2 * c0 - 2 * g0) : 1 ≤ genus G := by
  have hg : g0 ∈ {g : ℕ | ∃ σ : Equiv.Perm G.Dart, IsRotation G σ ∧
      (Nat.card W : ℤ) - (G.edgeSet.ncard : ℤ) + (numFaces G σ : ℤ) =
        2 * (Nat.card G.ConnectedComponent : ℤ) - 2 * (g : ℤ)} := by
    refine ⟨σ0, hr0, ?_⟩
    rw [numFaces_eq hiso, hF0, hE, hc0, hV]
    exact h0
  unfold genus
  rw [Nat.one_le_iff_ne_zero]
  intro hz
  have hm := Nat.sInf_mem ⟨g0, hg⟩
  rw [hz] at hm
  obtain ⟨σ, hr, he⟩ := hm
  haveI : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk r⟩
  haveI : Finite G.ConnectedComponent := Quot.finite _
  have hc : 1 ≤ Nat.card G.ConnectedComponent := Nat.card_pos
  have hF := card_quot_le (facePerm G σ) k (hk σ hr)
  rw [hD] at hF
  have hn := hnum _ hF
  rw [numFaces_eq hiso, hV, hE] at he
  clear hF
  push_cast at he
  omega

end Gen
def nxG : List ℕ := [0,4,6,2,8,0,7,1,3,7,0,4,6,0,0,2,8,3,3,0,0,4,1,0,0,0,0,1,4,0,0,2,0,0,0,0,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,8,6,7,1,5,0,0,0,0,0,0,0,5,0,0,0,0,1,0,0,0,1,5,0,0,0,0,0,0,0]
def pvG : List ℕ := [0,7,3,8,1,0,2,6,4,4,0,6,8,2,0,3,0,7,1,4,0,0,3,0,0,0,0,2,0,4,0,1,0,0,0,0,3,0,1,2,0,0,0,0,0,0,0,0,0,0,0,7,8,6,5,0,0,0,0,1,0,0,0,1,5,0,0,0,0,0,0,0,5,0,0,0,0,1,0,0,0]
def nxK5 : List ℕ := [0,4,1,2,3,0,0,0,0,4,0,0,2,3,0,0,0,0,4,3,0,0,1,0,0,0,0,1,2,4,0,0,0,0,0,0,1,3,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def pvK5 : List ℕ := [0,2,3,4,1,0,0,0,0,2,0,3,4,0,0,0,0,0,3,4,0,1,0,0,0,0,0,4,0,1,0,2,0,0,0,0,2,0,3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def nxK33 : List ℕ := [0,0,0,0,0,0,8,6,7,0,0,0,0,0,0,8,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,8,6,5,0,0,0,0,1,0,0,0,5,0,0,0,0,1,0,0,0,5,0,0,0,0,1,0,0,0]
def pvK33 : List ℕ := [0,0,0,0,0,0,7,8,6,0,0,0,0,0,0,7,8,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,6,7,1,5,0,0,0,0,0,0,0,1,5,0,0,0,0,0,0,0,1,5,0,0,0,0,0,0,0]
def colL : List ℕ := [0,0,1,2,3,0,4,5,6,3,0,4,6,7,0,2,0,8,4,7,0,1,9,0,0,0,0,1,2,9,0,6,0,0,0,0,6,3,7,9,0,0,0,0,0,0,0,0,0,0,0,5,8,2,5,4,0,0,0,2,0,0,0,0,8,0,0,0,5,0,0,0,2,6,0,0,0,8,0,0,0]
def repU : List ℕ := [0,0,0,0,0,0,0,1,1,2]
def repV : List ℕ := [1,2,3,4,6,7,8,4,8,4]

def tb (L : List ℕ) (u v : Fin 9) : Fin 9 := ⟨L.getD (9 * u.val + v.val) 0 % 9, Nat.mod_lt _ (by norm_num)⟩

def h1A (u v : Fin 9) : Prop := u.val < 5 ∧ v.val < 5 ∧ u.val ≠ v.val
def h2A (u v : Fin 9) : Prop :=
  ((u.val ≤ 1 ∨ u.val = 5) ∧ 6 ≤ v.val) ∨ (6 ≤ u.val ∧ (v.val ≤ 1 ∨ v.val = 5))
def gA (u v : Fin 9) : Prop := h1A u v ∨ h2A u v

instance (u v : Fin 9) : Decidable (h1A u v) :=
  inferInstanceAs (Decidable (u.val < 5 ∧ v.val < 5 ∧ u.val ≠ v.val))
instance (u v : Fin 9) : Decidable (h2A u v) :=
  inferInstanceAs (Decidable (((u.val ≤ 1 ∨ u.val = 5) ∧ 6 ≤ v.val) ∨
    (6 ≤ u.val ∧ (v.val ≤ 1 ∨ v.val = 5))))
instance (u v : Fin 9) : Decidable (gA u v) := inferInstanceAs (Decidable (h1A u v ∨ h2A u v))

def GG : SimpleGraph (Fin 9) where
  Adj := gA
  symm := ⟨fun u v h => by unfold gA h1A h2A at *; omega⟩
  loopless := ⟨fun u h => by unfold gA h1A h2A at h; omega⟩

instance : DecidableRel GG.Adj := fun u v => inferInstanceAs (Decidable (gA u v))

def H1 : GG.Subgraph where
  verts := {x | x.val < 5}
  Adj := h1A
  adj_sub := fun h => Or.inl h
  edge_vert := fun {v w} h => by unfold h1A at h; exact h.1
  symm := ⟨fun u v h => by unfold h1A at *; omega⟩

def H2 : GG.Subgraph where
  verts := {x | x.val ≤ 1 ∨ 5 ≤ x.val}
  Adj := h2A
  adj_sub := fun h => Or.inr h
  edge_vert := fun {v w} h => by unfold h2A at h; show v.val ≤ 1 ∨ 5 ≤ v.val; omega
  symm := ⟨fun u v h => by unfold h2A at *; omega⟩

instance : DecidablePred (· ∈ H1.verts) := fun x => inferInstanceAs (Decidable (x.val < 5))
instance : DecidablePred (· ∈ H2.verts) := fun x => inferInstanceAs (Decidable (x.val ≤ 1 ∨ 5 ≤ x.val))
instance : DecidableRel H1.coe.Adj := fun a b => inferInstanceAs (Decidable (h1A a.1 b.1))
instance : DecidableRel H2.coe.Adj := fun a b => inferInstanceAs (Decidable (h2A a.1 b.1))

def stb (S : Set (Fin 9)) [DecidablePred (· ∈ S)] (L : List ℕ) (u v : S) : S :=
  if h : tb L u.1 v.1 ∈ S then ⟨_, h⟩ else u

/-! ### The whole graph: genus at most one -/

def σG : Equiv.Perm GG.Dart :=
  rotP GG (tb nxG) (tb pvG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma rotG : IsRotation GG σG := isRot σG (tb nxG) (fun d => rfl) (by
  have h : ∀ u v w : Fin 9, GG.Adj u v → GG.Adj u w →
      ∃ k < 8, (rotSt (tb nxG))^[k] (u, v) = (u, w) := by decide +kernel
  intro u v w h1 h2
  obtain ⟨k, _, hk⟩ := h u v w h1 h2
  exact ⟨k, hk⟩)

def colG (p : Fin 9 × Fin 9) : Fin 10 :=
  ⟨colL.getD (9 * p.1.val + p.2.val) 0 % 10, Nat.mod_lt _ (by norm_num)⟩
def repP (i : Fin 10) : Fin 9 × Fin 9 :=
  (⟨repU.getD i.val 0 % 9, Nat.mod_lt _ (by norm_num)⟩,
    ⟨repV.getD i.val 0 % 9, Nat.mod_lt _ (by norm_num)⟩)
lemma repAdj : ∀ i, GG.Adj (repP i).1 (repP i).2 := by decide +kernel
def repG (i : Fin 10) : GG.Dart := ⟨repP i, repAdj i⟩

lemma facesG : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm GG σG))) = 10 :=
  faces_eq (facePerm GG σG) (faceSt (tb nxG)) (fun d => rfl) 10 colG
    (by
      have h : ∀ u v : Fin 9, GG.Adj u v → colG (faceSt (tb nxG) (u, v)) = colG (u, v) := by
        decide +kernel
      exact fun d => h d.fst d.snd d.adj)
    repG (by decide +kernel)
    (by
      have h : ∀ u v : Fin 9, GG.Adj u v →
          ∃ k < 8, (faceSt (tb nxG))^[k] (repP (colG (u, v))) = (u, v) := by decide +kernel
      intro d
      obtain ⟨k, _, hk⟩ := h d.fst d.snd d.adj
      exact ⟨k, hk⟩)

lemma isoG : ∀ v : Fin 9, ∃ w, GG.Adj v w := by decide +kernel
lemma ccG : Nat.card GG.ConnectedComponent = 1 := cc_one 0 (by decide +kernel)
lemma dartG : Fintype.card GG.Dart = 38 := by rw [card_dart]; decide +kernel
lemma edgeG : GG.edgeSet.ncard = 19 := by
  have := ncard_edge (G := GG); rw [dartG] at this; omega

lemma genusG : genus GG ≤ 1 :=
  genus_le σG rotG isoG 10 19 1 9 1 facesG edgeG ccG (by simp) (by norm_num)

/-! ### K5 -/

def σ1 : Equiv.Perm H1.coe.Dart :=
  rotP H1.coe (stb H1.verts nxK5) (stb H1.verts pvK5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

lemma rot1 : IsRotation H1.coe σ1 := isRot σ1 (stb H1.verts nxK5) (fun d => rfl) (by
  have h : ∀ u v w : H1.verts, H1.coe.Adj u v → H1.coe.Adj u w →
      ∃ k < 5, (rotSt (stb H1.verts nxK5))^[k] (u, v) = (u, w) := by decide +kernel
  intro u v w h1 h2
  obtain ⟨k, _, hk⟩ := h u v w h1 h2
  exact ⟨k, hk⟩)

def rep1 (_ : Fin 1) : H1.coe.Dart := ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩

lemma faces1 : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm H1.coe σ1))) = 1 :=
  faces_eq (facePerm H1.coe σ1) (faceSt (stb H1.verts nxK5)) (fun d => rfl) 1 (fun _ => 0)
    (fun _ => rfl) rep1 (fun _ => Subsingleton.elim _ _)
    (by
      have h : ∀ u v : H1.verts, H1.coe.Adj u v →
          ∃ k < 21, (faceSt (stb H1.verts nxK5))^[k] (rep1 0).toProd = (u, v) := by
        decide +kernel
      intro d
      obtain ⟨k, _, hk⟩ := h d.fst d.snd d.adj
      exact ⟨k, hk⟩)

lemma iso1 : ∀ v : H1.verts, ∃ w, H1.coe.Adj v w := by decide +kernel
lemma cc1 : Nat.card H1.coe.ConnectedComponent = 1 := cc_one ⟨0, by decide⟩ (by decide +kernel)
lemma dart1 : Fintype.card H1.coe.Dart = 20 := by rw [card_dart]; decide +kernel
lemma edge1 : H1.coe.edgeSet.ncard = 10 := by
  have := ncard_edge (G := H1.coe); rw [dart1] at this; omega
lemma V1 : Nat.card H1.verts = 5 := by rw [Nat.card_eq_fintype_card]; decide +kernel
lemma deg1 : ∀ v u : H1.verts, H1.coe.Adj v u → ∃ w, H1.coe.Adj v w ∧ w ≠ u := by decide +kernel

lemma genus1 : 1 ≤ genus H1.coe :=
  genus_pos ⟨0, by decide⟩ 3 5 10 V1 edge1 dart1 iso1 (fun σ hr => faceK3 σ hr deg1)
    (fun F h => by omega) σ1 rot1 1 1 3 faces1 cc1 (by norm_num)

/-! ### K33 -/

def σ2 : Equiv.Perm H2.coe.Dart :=
  rotP H2.coe (stb H2.verts nxK33) (stb H2.verts pvK33) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

lemma rot2 : IsRotation H2.coe σ2 := isRot σ2 (stb H2.verts nxK33) (fun d => rfl) (by
  have h : ∀ u v w : H2.verts, H2.coe.Adj u v → H2.coe.Adj u w →
      ∃ k < 4, (rotSt (stb H2.verts nxK33))^[k] (u, v) = (u, w) := by decide +kernel
  intro u v w h1 h2
  obtain ⟨k, _, hk⟩ := h u v w h1 h2
  exact ⟨k, hk⟩)

def rep2 (_ : Fin 1) : H2.coe.Dart := ⟨(⟨0, by decide⟩, ⟨6, by decide⟩), by decide⟩

lemma faces2 : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm H2.coe σ2))) = 1 :=
  faces_eq (facePerm H2.coe σ2) (faceSt (stb H2.verts nxK33)) (fun d => rfl) 1 (fun _ => 0)
    (fun _ => rfl) rep2 (fun _ => Subsingleton.elim _ _)
    (by
      have h : ∀ u v : H2.verts, H2.coe.Adj u v →
          ∃ k < 19, (faceSt (stb H2.verts nxK33))^[k] (rep2 0).toProd = (u, v) := by
        decide +kernel
      intro d
      obtain ⟨k, _, hk⟩ := h d.fst d.snd d.adj
      exact ⟨k, hk⟩)

lemma iso2 : ∀ v : H2.verts, ∃ w, H2.coe.Adj v w := by decide +kernel
lemma cc2 : Nat.card H2.coe.ConnectedComponent = 1 := cc_one ⟨0, by decide⟩ (by decide +kernel)
lemma dart2 : Fintype.card H2.coe.Dart = 18 := by rw [card_dart]; decide +kernel
lemma edge2 : H2.coe.edgeSet.ncard = 9 := by
  have := ncard_edge (G := H2.coe); rw [dart2] at this; omega
lemma V2 : Nat.card H2.verts = 6 := by rw [Nat.card_eq_fintype_card]; decide +kernel
lemma deg2 : ∀ v u : H2.verts, H2.coe.Adj v u → ∃ w, H2.coe.Adj v w ∧ w ≠ u := by decide +kernel
lemma bip2 : ∀ u v : H2.verts, H2.coe.Adj u v →
    (fun x : H2.verts => decide (6 ≤ x.1.val)) u ≠ (fun x : H2.verts => decide (6 ≤ x.1.val)) v := by
  decide +kernel

lemma genus2 : 1 ≤ genus H2.coe :=
  genus_pos ⟨0, by decide⟩ 4 6 9 V2 edge2 dart2 iso2
    (fun σ hr => faceK4 σ hr deg2 _ bip2)
    (fun F h => by omega) σ2 rot2 1 1 2 faces2 cc2 (by norm_num)

/-! ### Assembly -/

lemma disj12 : Disjoint H1.edgeSet H2.edgeSet := by
  rw [Set.disjoint_left]
  intro e
  refine Sym2.ind (fun u v => ?_) e
  intro h1 h2
  rw [Subgraph.mem_edgeSet] at h1 h2
  have a : h1A u v := h1
  have b : h2A u v := h2
  unfold h1A at a; unfold h2A at b; omega

lemma inter12 : (H1.verts ∩ H2.verts).ncard ≤ 2 := by
  have hs : H1.verts ∩ H2.verts ⊆ ({0, 1} : Set (Fin 9)) := by
    rintro x ⟨h1, h2⟩
    have h1' : x.val < 5 := h1
    have h2' : x.val ≤ 1 ∨ 5 ≤ x.val := h2
    have : x.val = 0 ∨ x.val = 1 := by omega
    rcases this with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  calc _ ≤ ({0, 1} : Set (Fin 9)).ncard := Set.ncard_le_ncard hs (Set.toFinite _)
    _ = 2 := Set.ncard_pair (by decide)

end P159627

open P159627 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159627.main) := by
  intro h
  have hyp : ∀ i j : Fin 2, i ≠ j →
      Disjoint (![H1, H2] i).edgeSet (![H1, H2] j).edgeSet ∧
        ((![H1, H2] i).verts ∩ (![H1, H2] j).verts).ncard ≤ 2 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨disj12, inter12⟩
    · refine ⟨disj12.symm, ?_⟩
      show (H2.verts ∩ H1.verts).ncard ≤ 2
      rw [Set.inter_comm]; exact inter12
    · exact absurd rfl hij
  have key := h (Fin 9) GG 2 ![H1, H2] hyp
  rw [Fin.sum_univ_two] at key
  have e0 : (![H1, H2] 0) = H1 := rfl
  have e1 : (![H1, H2] 1) = H2 := rfl
  rw [e0, e1] at key
  have := genus1
  have := genus2
  have := genusG
  omega

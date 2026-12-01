import OMAStatements.S_arxiv_2607_23462
import Mathlib

namespace OMA.P_arxiv_2607_23462

open OMA.S_arxiv_2607_23462

/-- Adjacency predicate for the 18-vertex diamond-free claw-free cubic graph `H` (the truncation
of the 6-vertex cubic multigraph with two parallel-edge lobes joined by a bridge):
triangles are `{0,1,2}`, `{3,4,5}`, `{6,7,8}`, `{9,10,11}`, `{12,13,14}`, `{15,16,17}`,
and inter-triangle edges are `0-3, 1-4, 2-6, 5-7, 8-17, 9-12, 10-13, 11-15, 14-16`. -/
def n (u v : Fin 18) : Bool :=
  let a := u.val
  let b := v.val
  (a != b && a / 3 == b / 3) ||
  (a == 0 && b == 3) || (a == 3 && b == 0) ||
  (a == 1 && b == 4) || (a == 4 && b == 1) ||
  (a == 2 && b == 6) || (a == 6 && b == 2) ||
  (a == 5 && b == 7) || (a == 7 && b == 5) ||
  (a == 8 && b == 17) || (a == 17 && b == 8) ||
  (a == 9 && b == 12) || (a == 12 && b == 9) ||
  (a == 10 && b == 13) || (a == 13 && b == 10) ||
  (a == 11 && b == 15) || (a == 15 && b == 11) ||
  (a == 14 && b == 16) || (a == 16 && b == 14)

lemma L : ∀ u v : Fin 18, n u v = true → n v u = true := by decide
lemma T : ∀ u : Fin 18, n u u = false := by decide

def H : SimpleGraph (Fin 18) where
  Adj u v := n u v = true
  symm := ⟨HAdj_symm⟩
  loopless := ⟨fun u h => by rw [T u] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel H.Adj := fun u v => inferInstanceAs (Decidable (n u v = true))

lemma P : ∀ v : Fin 18, (Finset.univ.filter (fun u => n v u = true)).card = 3 := by
  decide

lemma a2 : IsCubic H := by
  unfold IsCubic
  intro v
  rw [SimpleGraph.degree]
  convert P v using 1
  congr 1
  ext u
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rfl

/-- The two triangle neighbors and one external neighbor of each vertex in `H`. -/
def I (v : Fin 18) : Fin 18 :=
  ⟨3 * (v.val / 3) + (v.val % 3 + 1) % 3, by omega⟩

def J (v : Fin 18) : Fin 18 :=
  ⟨3 * (v.val / 3) + (v.val % 3 + 2) % 3, by omega⟩

def a6 (v : Fin 18) : Fin 18 :=
  match v.val with
  | 0 => 3 | 3 => 0 | 1 => 4 | 4 => 1 | 2 => 6 | 6 => 2 | 5 => 7 | 7 => 5
  | 8 => 17 | 17 => 8 | 9 => 12 | 12 => 9 | 10 => 13 | 13 => 10
  | 11 => 15 | 15 => 11 | 14 => 16 | 16 => 14 | _ => 0

lemma A : ∀ v u : Fin 18, n v u = true →
    u = I v ∨ u = J v ∨ u = a6 v := by decide

lemma a0 : ∀ v : Fin 18, n (I v) (J v) = true := by decide

lemma K {α : Type*} {x y z a b c : α}
    (ha : a = x ∨ a = y ∨ a = z) (hb : b = x ∨ b = y ∨ b = z) (Z : c = x ∨ c = y ∨ c = z)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) ∨
    (a = x ∧ c = y) ∨ (a = y ∧ c = x) ∨
    (b = x ∧ c = y) ∨ (b = y ∧ c = x) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases Z with rfl | rfl | rfl <;> simp_all

lemma Y : IsClawFree H := by
  intro v a b c hva hvb hvc hab hac hbc
  have X : H.Adj (I v) (J v) := a0 v
  have a4 : H.Adj (J v) (I v) := L _ _ X
  rcases K (A v a hva) (A v b hvb) (A v c hvc)
      hab hac hbc with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl X
  · exact Or.inl a4
  · exact Or.inr (Or.inl X)
  · exact Or.inr (Or.inl a4)
  · exact Or.inr (Or.inr X)
  · exact Or.inr (Or.inr a4)

lemma B : ∀ u v : Fin 18, n u v = true →
    (Finset.univ.filter (fun w : Fin 18 => n u w = true ∧ n v w = true)).card ≤ 1 := by
  decide

lemma M : IsDiamondFree H := by
  intro u v x y huv hux hvx huy hvy
  have a5 := B u v huv
  exact Finset.card_le_one.mp a5
    x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hux, hvx⟩)
    y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, huy, hvy⟩)

/-- Explicit parent tree rooted at vertex 0 showing `H` is connected. -/
def C (v : Fin 18) : Fin 18 :=
  match v.val with
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 3 | 5 => 3
  | 6 => 2 | 7 => 6 | 8 => 6 | 17 => 8 | 15 => 17 | 16 => 17
  | 11 => 15 | 9 => 11 | 10 => 11 | 12 => 9 | 13 => 12 | 14 => 12
  | _ => 0

def F (v : Fin 18) : ℕ :=
  match v.val with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2
  | 6 => 2 | 7 => 3 | 8 => 3 | 17 => 4 | 15 => 5 | 16 => 5
  | 11 => 6 | 9 => 7 | 10 => 7 | 12 => 8 | 13 => 9 | 14 => 9
  | _ => 0

lemma U : ∀ v : Fin 18, v ≠ 0 →
    n v (C v) = true ∧ F (C v) < F v := by decide

lemma r : ∀ v : Fin 18, H.Reachable v 0 := by
  have b4 : ∀ d (v : Fin 18), F v ≤ d → H.Reachable v 0 := by
    intro d
    induction d with
    | zero =>
      intro v hv
      have h0 : v = 0 := by
        revert v hv; decide
      subst h0; exact SimpleGraph.Reachable.refl 0
    | succ d ih =>
      intro v hv
      by_cases h0 : v = 0
      · subst h0; exact SimpleGraph.Reachable.refl 0
      · obtain ⟨hadj, hlt⟩ := U v h0
        exact SimpleGraph.Adj.reachable hadj |>.trans (ih (C v) (by omega))
  intro v
  exact b4 9 v (by revert v; decide)

lemma V : H.Connected := by
  refine ⟨fun u v => (r u).trans (r v).symm⟩

lemma W : ¬ Nonempty (H ≃g triangularPrism) := by
  rintro ⟨e⟩
  have Z := Fintype.card_congr e.toEquiv
  norm_num at Z

/-- The 13 edges inside the left lobe `{0..8}` of `H`. -/
def l : Fin 13 → Fin 18 × Fin 18
  | ⟨0, _⟩  => (0, 1)
  | ⟨1, _⟩  => (0, 2)
  | ⟨2, _⟩  => (1, 2)
  | ⟨3, _⟩  => (3, 4)
  | ⟨4, _⟩  => (3, 5)
  | ⟨5, _⟩  => (4, 5)
  | ⟨6, _⟩  => (6, 7)
  | ⟨7, _⟩  => (6, 8)
  | ⟨8, _⟩  => (7, 8)
  | ⟨9, _⟩  => (0, 3)
  | ⟨10, _⟩ => (1, 4)
  | ⟨11, _⟩ => (2, 6)
  | ⟨12, _⟩ => (5, 7)

def g (i : Fin 13) : Sym2 (Fin 18) :=
  let p := l i
  s(p.1, p.2)

lemma E : ∀ i : Fin 13, n (l i).1 (l i).2 = true := by decide

lemma G : ∀ i : Fin 13, (l i).1 < (l i).2 := by decide

lemma Q : Function.Injective l := by
  intro i j h
  revert i j h; decide

lemma R : Function.Injective g := by
  intro i j h
  have hi := G i
  have hj := G j
  simp only [g, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Q (Prod.ext h1 h2)
  · exfalso
    have : (l i).1 < (l i).1 := by
      calc (l i).1 < (l i).2 := hi
        _ = (l j).1 := h2
        _ < (l j).2 := hj
        _ = (l i).1 := h1.symm
    exact lt_irrefl _ this

/-- Two lobe edges are strongly compatible (can receive the same color in a strong edge coloring). -/
def o (i j : Fin 13) : Bool :=
  let a := (l i).1
  let b := (l i).2
  let c := (l j).1
  let d := (l j).2
  a != c && a != d && b != c && b != d &&
  !n a c && !n a d && !n b c && !n b d

/-- No 3 of the 13 lobe edges are pairwise strongly compatible (max induced matching size is 2). -/
lemma D :
    ∀ i j k : Fin 13, i ≠ j → i ≠ k → j ≠ k →
      o i j = true → o i k = true → o j k = false := by
  decide

lemma m {c : Sym2 (Fin 18) → Fin 6}
    (Z : ∀ e₁ ∈ H.edgeSet, ∀ e₂ ∈ H.edgeSet, e₁ ≠ e₂ → c e₁ = c e₂ →
      ∀ u ∈ e₁, ∀ v ∈ e₂, u ≠ v ∧ ¬ H.Adj u v)
    {i j : Fin 13} (hij : i ≠ j) (hceq : c (g i) = c (g j)) :
    o i j = true := by
  have hi : g i ∈ H.edgeSet := E i
  have hj : g j ∈ H.edgeSet := E j
  have b5 : g i ≠ g j := fun h => hij (R h)
  have O := Z (g i) hi (g j) hj b5 hceq
  set a := (l i).1
  set b := (l i).2
  set p := (l j).1
  set q := (l j).2
  have ha : a ∈ g i := Sym2.mem_mk_left a b
  have hb : b ∈ g i := Sym2.mem_mk_right a b
  have hp : p ∈ g j := Sym2.mem_mk_left p q
  have hq : q ∈ g j := Sym2.mem_mk_right p q
  obtain ⟨hac, hHac⟩ := O a ha p hp
  obtain ⟨had, hHad⟩ := O a ha q hq
  obtain ⟨hbc, hHbc⟩ := O b hb p hp
  obtain ⟨hbd, hHbd⟩ := O b hb q hq
  have a7 : n a p = false := Bool.eq_false_iff.mpr hHac
  have a8 : n a q = false := Bool.eq_false_iff.mpr hHad
  have a9 : n b p = false := Bool.eq_false_iff.mpr hHbc
  have b0 : n b q = false := Bool.eq_false_iff.mpr hHbd
  simp only [o, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
  exact ⟨⟨⟨⟨⟨⟨⟨hac, had⟩, hbc⟩, hbd⟩, hHac'⟩, hHad'⟩, hHbc'⟩, hHbd'⟩

lemma N : ¬ IsStronglyEdgeColorable H 6 := by
  rintro ⟨c, hc⟩
  have a1 : ∀ col : Fin 6,
      (Finset.univ.filter (fun i : Fin 13 => c (g i) = col)).card ≤ 2 := by
    intro col
    by_contra hgt
    have h3 : 2 < (Finset.univ.filter (fun i : Fin 13 => c (g i) = col)).card :=
      Nat.lt_of_not_le hgt
    obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ :
        ∃ i ∈ Finset.univ.filter (fun i : Fin 13 => c (g i) = col),
        ∃ j ∈ Finset.univ.filter (fun i : Fin 13 => c (g i) = col),
        ∃ k ∈ Finset.univ.filter (fun i : Fin 13 => c (g i) = col),
        i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      set S := Finset.univ.filter (fun i : Fin 13 => c (g i) = col)
      have h1 : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := h1
      have h2 : (S.erase i).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega
      obtain ⟨j, hj⟩ := h2
      have b6 : j ≠ i := (Finset.mem_erase.mp hj).1
      have b7 : j ∈ S := (Finset.mem_erase.mp hj).2
      have b8 : ((S.erase i).erase j).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi]; omega
      obtain ⟨k, hk⟩ := b8
      have b9 : k ≠ j := (Finset.mem_erase.mp hk).1
      have c0 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have c1 : k ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
      exact ⟨i, hi, j, b7, k, c1, b6.symm, c0.symm, b9.symm⟩
    have b1 : c (g i) = col := (Finset.mem_filter.mp hi).2
    have b2 : c (g j) = col := (Finset.mem_filter.mp hj).2
    have b3 : c (g k) = col := (Finset.mem_filter.mp hk).2
    have X := m Z hij (b1.trans b2.symm)
    have c2 := m Z hik (b1.trans b3.symm)
    have c3 := m Z hjk (b2.trans b3.symm)
    have a3 := D i j k hij hik hjk X c2
    rw [c3] at a3
    exact Bool.false_ne_true a3.symm
  have c4 : ∑ col : Fin 6,
      (Finset.univ.filter (fun i : Fin 13 => c (g i) = col)).card = 13 := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin 13)))
      (t := (Finset.univ : Finset (Fin 6)))
      (f := fun i => c (g i))
      (fun _ _ => Finset.mem_univ _)
    simpa using h.symm
  have a5 : ∑ col : Fin 6,
      (Finset.univ.filter (fun i : Fin 13 => c (g i) = col)).card ≤
      ∑ _col : Fin 6, 2 := Finset.sum_le_sum (fun col _ => a1 col)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at a5
  omega

end OMA.P_arxiv_2607_23462

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2607_23462.main) := by
  intro h
  exact OMA.P_arxiv_2607_23462.H_not_strong6
    (h 18 OMA.P_arxiv_2607_23462.H
      OMA.P_arxiv_2607_23462.H_connected
      OMA.P_arxiv_2607_23462.H_cubic
      OMA.P_arxiv_2607_23462.H_clawFree
      OMA.P_arxiv_2607_23462.H_diamondFree
      OMA.P_arxiv_2607_23462.H_not_prism)

import OMAStatements.S_arxiv_2401_12883
import Mathlib

/-!
Disproof of Conjecture 6.1 of arXiv 2401.12883 (Asgarli, Krehbiel, Levinson, Russell).

Two connected chordal graphs on 9 vertices with 13 edges (graph6 strings H??EDvf and H?b@`fM):
* A: a K4 on {0,6,7,8}, vertex 1 joined to 6 and 8, vertex 2 joined to 7 and 8, pendant
  vertices 3 and 4 at 7, pendant vertex 5 at 8;
* B: triangles {0,4,8}, {0,5,8}, {1,5,8}, triangles {2,6,7}, {3,6,7}, and the edge 6-8.
Their k-coloring graphs have the same number of edges for every k, but at k = 3 graph A has no
proper coloring (it contains K4) while B has 24.

Method. An edge of the coloring graph, oriented, is a colouring c together with a vertex v and a
new colour x for v; these are exactly the proper colourings of G with a true twin of v added
(`plus`). So 2 * pairsCount G k is a sum over v of chromatic counts (`twice_pairs`). All these
graphs are chordal, so each count is a product of factors (k - d) along a simplicial elimination
(`remove_count`, `elim_spec`); the elimination orders are found and checked by `decide`, and the
two resulting polynomials agree (`poly`).
-/

namespace OMA.P2401

/-- Proper colorings for a Bool adjacency matrix. -/
abbrev Col (n k : ℕ) (A : Fin n → Fin n → Bool) :=
  {c : Fin n → Fin k // ∀ i j, A i j = true → c i ≠ c j}

def remove {n : ℕ} (A : Fin (n+1) → Fin (n+1) → Bool) (u : Fin (n+1)) : Fin n → Fin n → Bool :=
  fun i j => A (u.succAbove i) (u.succAbove j)

def nb {n : ℕ} (A : Fin (n+1) → Fin (n+1) → Bool) (u : Fin (n+1)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (A u (u.succAbove i) || A (u.succAbove i) u) = true)

def ok {n : ℕ} (A : Fin (n+1) → Fin (n+1) → Bool) (u : Fin (n+1)) : Bool :=
  !A u u && decide (∀ i ∈ nb A u, ∀ j ∈ nb A u, i ≠ j → (remove A u i j || remove A u j i) = true)

def elim : (n : ℕ) → (Fin n → Fin n → Bool) → Option (List ℕ)
  | 0, _ => some []
  | n+1, A => match (List.finRange (n+1)).find? (fun u => ok A u) with
    | none => none
    | some u => (elim n (remove A u)).map (fun L => (nb A u).card :: L)

def ins {n k : ℕ} (u : Fin (n+1)) (x : Fin k) (c : Fin n → Fin k) : Fin (n+1) → Fin k :=
  Fin.insertNth u x c

@[simp] theorem ins_same {n k : ℕ} (u : Fin (n+1)) (x : Fin k) (c : Fin n → Fin k) :
    ins u x c u = x := Fin.insertNth_apply_same _ _ _

@[simp] theorem ins_succAbove {n k : ℕ} (u : Fin (n+1)) (x : Fin k) (c : Fin n → Fin k)
    (i : Fin n) : ins u x c (u.succAbove i) = c i := Fin.insertNth_apply_succAbove _ _ _ _

theorem insert_proper {n k : ℕ} (A : Fin (n+1) → Fin (n+1) → Bool) (u : Fin (n+1))
    (hloop : A u u = false) (c : Fin n → Fin k) (x : Fin k) :
    (∀ i j, A i j = true → ins u x c i ≠ ins u x c j) ↔
      (∀ i j, remove A u i j = true → c i ≠ c j) ∧ (∀ i ∈ nb A u, x ≠ c i) := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i hi => ?_⟩
    · simpa using h (u.succAbove i) (u.succAbove j) hij
    · simp only [nb, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true] at hi
      rcases hi with hi | hi
      · simpa using h u (u.succAbove i) hi
      · simpa using (h (u.succAbove i) u hi).symm
  · rintro ⟨h1, h2⟩ i j hij
    rcases Fin.eq_self_or_eq_succAbove u i with hi | ⟨i', hi⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove u j with hj | ⟨j', hj⟩ <;> subst hi hj
    · simp [hloop] at hij
    · simpa using h2 j' (by simp [nb, hij])
    · simpa using (h2 i' (by simp [nb, hij])).symm
    · simpa using h1 i' j' hij

theorem remove_count {n : ℕ} (k : ℕ) (A : Fin (n+1) → Fin (n+1) → Bool) (u : Fin (n+1))
    (h : ok A u = true) :
    Fintype.card (Col (n+1) k A) = Fintype.card (Col n k (remove A u)) * (k - (nb A u).card) := by
  simp only [ok, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨hloop, hcl⟩ := h
  let F : Col n k (remove A u) → Type := fun c => {x : Fin k // ∀ i ∈ nb A u, x ≠ c.1 i}
  have e : Col (n+1) k A ≃ Σ c, F c :=
    { toFun := fun d =>
        have hd := (insert_proper A u hloop (u.removeNth d.1) (d.1 u)).1
          (by unfold ins; rw [Fin.insertNth_self_removeNth]; exact d.2)
        ⟨⟨u.removeNth d.1, hd.1⟩, ⟨d.1 u, hd.2⟩⟩
      invFun := fun p => ⟨ins u p.2.1 p.1.1,
        (insert_proper A u hloop p.1.1 p.2.1).2 ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun d => by
        apply Subtype.ext
        exact Fin.insertNth_self_removeNth u d.1
      right_inv := fun p => by
        exact Sigma.subtype_ext (Subtype.ext (by dsimp only; simp [ins]))
          (by dsimp only; simp [ins]) }
  classical
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hF : ∀ c, Fintype.card (F c) = k - (nb A u).card := by
    intro c
    have hinj : Set.InjOn c.1 (nb A u) := by
      intro i hi j hj hij
      by_contra hne
      have := hcl i hi j hj hne
      simp only [Bool.or_eq_true] at this
      rcases this with h' | h'
      · exact c.2 i j h' hij
      · exact c.2 j i h' hij.symm
    rw [Fintype.card_subtype]
    have hs : (Finset.univ.filter fun x => ∀ i ∈ nb A u, x ≠ c.1 i) = ((nb A u).image c.1)ᶜ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        Finset.mem_image, not_exists, not_and]
      exact ⟨fun h i hi he => h i hi he.symm, fun h i hi he => h i hi he.symm⟩
    rw [hs, Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injOn hinj]
  simp only [hF, Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem card_col_zero (k : ℕ) (A : Fin 0 → Fin 0 → Bool) : Fintype.card (Col 0 k A) = 1 := by
  rw [Fintype.card_eq_one_iff]
  exact ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
    fun c => Subtype.ext (funext fun i => Fin.elim0 i)⟩

theorem elim_spec : ∀ (n : ℕ) (A : Fin n → Fin n → Bool) (L : List ℕ), elim n A = some L →
    ∀ k, Fintype.card (Col n k A) = (L.map (fun d => k - d)).prod
  | 0, A, L, h, k => by
    simp only [elim, Option.some.injEq] at h
    subst h
    simpa using card_col_zero k A
  | n+1, A, L, h, k => by
    simp only [elim] at h
    split at h
    · simp at h
    · rename_i u hu
      have hok : ok A u = true := by simpa using List.find?_some hu
      obtain ⟨L', hL', rfl⟩ := Option.map_eq_some_iff.1 h
      rw [remove_count k A u hok, elim_spec n _ L' hL' k]
      simp [mul_comm]

/-- `A` with a new vertex 0 joined to `v` and to the neighbours of `v` (a true twin of `v`). -/
def plus {n : ℕ} (A : Fin n → Fin n → Bool) (v : Fin n) : Fin (n+1) → Fin (n+1) → Bool :=
  fun i j => Fin.cases (Fin.cases false (fun b => b == v || A v b) j)
    (fun a => Fin.cases (a == v || A v a) (fun b => A a b) j) i

def cns {n k : ℕ} (x : Fin k) (c : Fin n → Fin k) : Fin (n+1) → Fin k := Fin.cons x c

theorem cons_proper {n k : ℕ} (A : Fin n → Fin n → Bool) (v : Fin n) (c : Fin n → Fin k)
    (x : Fin k) :
    (∀ i j, plus A v i j = true → cns x c i ≠ cns x c j) ↔
      (∀ i j, A i j = true → c i ≠ c j) ∧ x ≠ c v ∧ ∀ u, A v u = true → x ≠ c u := by
  simp only [Fin.forall_fin_succ, plus, cns, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
    Fin.cons_succ, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    exact ⟨fun i j h => (h2 i).2 j h, h1 v (.inl rfl), fun u hu => h1 u (.inr hu)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨by simp, fun j hj => ?_⟩, fun i => ⟨fun hi => ?_, fun j h => h1 i j h⟩⟩
    · rcases hj with rfl | hj
      · exact h2
      · exact h3 j hj
    · rcases hi with rfl | hi
      · exact h2.symm
      · exact (h3 i hi).symm

/-- The simple graph with Bool adjacency matrix `A`. -/
def gr {n : ℕ} (A : Fin n → Fin n → Bool) (hs : ∀ i j, A i j = A j i) (hl : ∀ i, A i i = false) :
    SimpleGraph (Fin n) where
  Adj i j := A i j = true
  symm := ⟨fun i j h => by rw [hs]; exact h⟩
  loopless := ⟨fun i h => by rw [hl] at h; exact Bool.false_ne_true h⟩

open OMA.S_arxiv_2401_12883

/-- Recolourings of vertex `v` of the colouring `c`: new colours for `v` keeping it proper. -/
abbrev Recol {n k : ℕ} (A : Fin n → Fin n → Bool) (c : Fin n → Fin k) (v : Fin n) :=
  {x : Fin k // x ≠ c v ∧ ∀ u, A v u = true → x ≠ c u}

theorem degree_eq {n k : ℕ} (A : Fin n → Fin n → Bool) (hs : ∀ i j, A i j = A j i)
    (hl : ∀ i, A i i = false) (c : ProperColoring (gr A hs hl) k) :
    Nat.card ((coloringGraph (gr A hs hl) k).neighborSet c) = ∑ v, Nat.card (Recol A c.1 v) := by
  classical
  rw [← Nat.card_sigma]
  symm
  let f : (Σ v, Recol A c.1 v) → (coloringGraph (gr A hs hl) k).neighborSet c :=
    fun p => ⟨⟨Function.update c.1 p.1 p.2.1, by
      intro i j hij
      have hij' : A i j = true := hij
      by_cases hi : i = p.1 <;> by_cases hj : j = p.1
      · subst hi hj; rw [hl] at hij'; exact absurd hij' Bool.false_ne_true
      · subst hi; simpa [Function.update, hj] using p.2.2.2 j hij'
      · subst hj; rw [hs] at hij'; simpa [Function.update, hi] using (p.2.2.2 i hij').symm
      · simpa [Function.update, hi, hj] using c.2 i j hij⟩, by
      show Set.ncard _ = 1
      rw [Set.ncard_eq_one]
      refine ⟨p.1, ?_⟩
      ext i
      by_cases hi : i = p.1
      · subst hi; simpa using p.2.2.1.symm
      · simp [Function.update, hi]⟩
  apply Nat.card_eq_of_bijective f
  constructor
  · rintro ⟨v, x⟩ ⟨w, y⟩ h
    have h' : Function.update c.1 v x.1 = Function.update c.1 w y.1 :=
      congrArg (fun d : (coloringGraph (gr A hs hl) k).neighborSet c => d.1.1) h
    have hvw : v = w := by
      by_contra hne
      have := congrFun h' v
      simp [Function.update, hne] at this
      exact x.2.1 this
    subst hvw
    have := congrFun h' v
    simp at this
    exact Sigma.subtype_ext rfl this
  · rintro ⟨d, hd⟩
    have hd' : Set.ncard {i | c.1 i ≠ d.1 i} = 1 := hd
    obtain ⟨v, hv⟩ := Set.ncard_eq_one.1 hd'
    have hoff : ∀ i, i ≠ v → c.1 i = d.1 i := by
      intro i hi
      by_contra hne
      have : i ∈ ({v} : Set (Fin n)) := hv ▸ hne
      exact hi this
    have hvv : c.1 v ≠ d.1 v := by
      have : v ∈ {i | c.1 i ≠ d.1 i} := hv ▸ rfl
      exact this
    refine ⟨⟨v, ⟨d.1 v, fun h => hvv h.symm, fun u hu => ?_⟩⟩, ?_⟩
    · have huv : u ≠ v := by
        rintro rfl; rw [hl] at hu; exact Bool.false_ne_true hu
      rw [hoff u huv]
      exact d.2 v u hu
    · apply Subtype.ext; apply Subtype.ext
      funext i
      show Function.update c.1 v (d.1 v) i = d.1 i
      by_cases hi : i = v
      · subst hi; simp
      · rw [Function.update_of_ne hi, hoff i hi]

theorem twice_pairs {n : ℕ} (A : Fin n → Fin n → Bool) (hs : ∀ i j, A i j = A j i)
    (hl : ∀ i, A i i = false) (k : ℕ) :
    2 * pairsCount (gr A hs hl) k = ∑ v, Fintype.card (Col (n+1) k (plus A v)) := by
  classical
  have hplus : ∀ v, Fintype.card (Col (n+1) k (plus A v)) =
      ∑ c : ProperColoring (gr A hs hl) k, Nat.card (Recol A c.1 v) := by
    intro v
    rw [← Nat.card_sigma, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact
      { toFun := fun d =>
          have hd := (cons_proper A v (Fin.tail d.1) (d.1 0)).1
            (by unfold cns; rw [Fin.cons_self_tail]; exact d.2)
          ⟨⟨Fin.tail d.1, hd.1⟩, ⟨d.1 0, hd.2⟩⟩
        invFun := fun p => ⟨cns p.2.1 p.1.1, (cons_proper A v p.1.1 p.2.1).2 ⟨p.1.2, p.2.2⟩⟩
        left_inv := fun d => by
          apply Subtype.ext
          exact Fin.cons_self_tail d.1
        right_inv := fun p => by
          exact Sigma.subtype_ext (Subtype.ext (by dsimp only; simp [cns]))
            (by dsimp only; simp [cns]) }
  simp only [hplus]
  rw [Finset.sum_comm, pairsCount, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← degree_eq A hs hl c, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

/-- Edge lists of the two graphs. -/
def LA : List (ℕ × ℕ) := [(0,6),(0,7),(0,8),(1,6),(1,8),(2,7),(2,8),(3,7),(4,7),(5,8),(6,7),(6,8),(7,8)]
def LB : List (ℕ × ℕ) := [(0,4),(0,5),(0,8),(1,5),(1,8),(2,6),(2,7),(3,6),(3,7),(4,8),(5,8),(6,7),(6,8)]

def eA : Fin 9 → Fin 9 → Bool := fun i j => decide ((i.val, j.val) ∈ LA ∨ (j.val, i.val) ∈ LA)
def eB : Fin 9 → Fin 9 → Bool := fun i j => decide ((i.val, j.val) ∈ LB ∨ (j.val, i.val) ∈ LB)

theorem hsA : ∀ i j, eA i j = eA j i := by decide
theorem hlA : ∀ i, eA i i = false := by decide
theorem hsB : ∀ i j, eB i j = eB j i := by decide
theorem hlB : ∀ i, eB i i = false := by decide

def LsA : Fin 9 → List ℕ := ![[4,3,2,2,1,1,1,2,1,0], [3,3,2,2,1,1,1,2,1,0], [3,3,2,2,1,1,1,2,1,0],
  [2,3,2,2,1,1,1,2,1,0], [2,3,2,2,1,1,1,2,1,0], [2,3,2,2,1,1,1,2,1,0], [4,3,3,2,1,1,1,2,1,0],
  [4,2,3,2,2,3,1,2,1,0], [4,3,3,1,1,2,3,2,1,0]]
def LsB : Fin 9 → List ℕ := ![[2,2,2,3,3,2,1,1,1,0], [3,2,2,2,2,2,1,1,1,0], [3,2,2,2,2,2,1,1,1,0],
  [3,2,2,2,2,2,1,1,1,0], [3,2,2,2,2,2,1,1,1,0], [3,3,2,2,2,2,1,1,1,0], [2,3,3,2,2,1,2,2,1,0],
  [2,3,3,2,2,2,1,1,1,0], [3,2,2,3,3,2,2,1,1,0]]

theorem elimA : ∀ v : Fin 9, elim 10 (plus eA v) = some (LsA v) := by decide +kernel
theorem elimB : ∀ v : Fin 9, elim 10 (plus eB v) = some (LsB v) := by decide +kernel
theorem chromA : elim 9 eA = some [3, 2, 2, 1, 1, 1, 2, 1, 0] := by decide +kernel
theorem chromB : elim 9 eB = some [2, 2, 2, 2, 2, 1, 1, 1, 0] := by decide +kernel

theorem poly (k : ℕ) : ∑ v : Fin 9, ((LsA v).map (fun d => k - d)).prod =
    ∑ v : Fin 9, ((LsB v).map (fun d => k - d)).prod := by
  rcases Nat.lt_or_ge k 4 with h | h
  · interval_cases k <;> decide
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have e0 : 4 + m - 0 = m + 4 := by omega
    have e1 : 4 + m - 1 = m + 3 := by omega
    have e2 : 4 + m - 2 = m + 2 := by omega
    have e3 : 4 + m - 3 = m + 1 := by omega
    have e4 : 4 + m - 4 = m := by omega
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, LsA, LsB, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, e0, e1, e2, e3, e4, Matrix.cons_val_zero, Matrix.cons_val_succ]
    ring

theorem pairs_eq (k : ℕ) : pairsCount (gr eA hsA hlA) k = pairsCount (gr eB hsB hlB) k := by
  have h1 := twice_pairs eA hsA hlA k
  have h2 := twice_pairs eB hsB hlB k
  have h3 : ∑ v, Fintype.card (Col (9+1) k (plus eA v)) =
      ∑ v, Fintype.card (Col (9+1) k (plus eB v)) := by
    rw [Finset.sum_congr rfl (fun v _ => elim_spec 10 _ _ (elimA v) k),
      Finset.sum_congr rfl (fun v _ => elim_spec 10 _ _ (elimB v) k)]
    exact poly k
  omega

theorem chrom_ne : chromCount (gr eA hsA hlA) 3 ≠ chromCount (gr eB hsB hlB) 3 := by
  show Nat.card (Col 9 3 eA) ≠ Nat.card (Col 9 3 eB)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, elim_spec 9 eA _ chromA 3,
    elim_spec 9 eB _ chromB 3]
  decide

end OMA.P2401

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2401_12883.main) := by
  intro h
  exact OMA.P2401.chrom_ne (h 9 9 _ _ OMA.P2401.pairs_eq 3)

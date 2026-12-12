import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R2
import Mathlib

/-
# The 25-vertex case from a finite catalogue and an asymptotic density bound

Credit @ECqwq.  H1 follows from McKay's published extremal catalogue.
The inclusive archive minbip23_20x.g6 contains all six 23-vertex graphs
at distance 20, with 104, 103, 102, 101, 105 and 100 edges respectively.
https://users.cecs.anu.edu.au/~bdm/data/graphs.html
H2 is Theorem 2(b) of Balogh, Clemen and Lidický restricted to orders 25t.
https://arxiv.org/abs/2103.14179

All graph sums in this file count ordered pairs. Two low-degree deletions
give the sparse case. Uniform blow-up and a transversal give the dense case.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R3

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ H : SimpleGraph (Fin 23), H.CliqueFree 3 →
    (∑ u, ∑ v, if H.Adj u v then 1 else 0 : ℕ) ≤ 198 →
    ∃ f : Fin 23 → Bool, (∑ u, ∑ v, if H.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 38

def H2 : Prop :=
  ∃ M : ℕ, ∀ t ≥ M, ∀ H : SimpleGraph (Fin 25 × Fin t), H.CliqueFree 3 →
    3197 * (25*t) * (25*t-1) ≤ 10000 * (∑ p, ∑ q, if H.Adj p q then 1 else 0 : ℕ) →
    ∃ c : Fin 25 × Fin t → Bool,
      (∑ p, ∑ q, if H.Adj p q ∧ c p = c q then 1 else 0 : ℕ) ≤ 50*t^2

theorem free_remove {n : ℕ} (G : SimpleGraph (Fin (n+1))) (x : Fin (n+1))
    (ht : G.CliqueFree 3) : (G.comap x.succAbove).CliqueFree 3 :=
  SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap (Fin.succAboveEmb x) G).isContained ht

theorem split_symmetric {n : ℕ} (a : Fin (n+1) → Fin (n+1) → ℕ)
    (hs : ∀ i j, a i j = a j i) (hz : ∀ i, a i i = 0) (x : Fin (n+1)) :
    (∑ u, ∑ v, a u v) =
      (∑ u : Fin n, ∑ v : Fin n, a (x.succAbove u) (x.succAbove v)) + 2 * ∑ u, a x u := by
  rw [Fin.sum_univ_succAbove (fun u => ∑ v, a u v) x]
  have h (u : Fin n) := Fin.sum_univ_succAbove (a (x.succAbove u)) x
  simp_rw [h]
  rw [sum_add_distrib]
  have e : (∑ u : Fin n, a (x.succAbove u) x) = ∑ u : Fin n, a x (x.succAbove u) :=
    sum_congr rfl (fun u _ => hs _ _)
  rw [e, Fin.sum_univ_succAbove (a x) x, hz, zero_add]
  omega

theorem mass_remove {n : ℕ} (G : SimpleGraph (Fin (n+1))) (x : Fin (n+1)) :
    (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = (∑ u, ∑ v, if (G.comap x.succAbove).Adj u v then 1 else 0 : ℕ) + 2 * (∑ j, if G.Adj x j then 1 else 0 : ℕ) := by
  apply split_symmetric
  · intro i j
    rw [G.adj_comm]
  · simp

theorem small_row {n k : ℕ} (G : SimpleGraph (Fin n)) (h : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) < n * (k+1)) :
    ∃ x, (∑ j, if G.Adj x j then 1 else 0 : ℕ) ≤ k := by
  by_contra! bad
  have lower := sum_le_sum (s := (univ : Finset (Fin n)))
    (fun i _ => show k+1 ≤ (∑ j, if G.Adj i j then 1 else 0 : ℕ) from bad i)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at lower
  exact (not_le_of_gt h) lower

theorem extend {n : ℕ} (G : SimpleGraph (Fin (n+1))) (x : Fin (n+1)) (f : Fin n → Bool) :
    ∃ g : Fin (n+1) → Bool, (∑ u, ∑ v, if G.Adj u v ∧ g u = g v then 1 else 0 : ℕ) ≤ (∑ u, ∑ v, if (G.comap x.succAbove).Adj u v ∧ f u = f v then 1 else 0 : ℕ) + 2 * ((∑ j, if G.Adj x j then 1 else 0 : ℕ) / 2) := by
  let add (b : Bool) : Fin (n+1) → Bool := x.insertNth b f
  let count (b : Bool) : ℕ := ∑ v : Fin n, if G.Adj x (x.succAbove v) ∧ b = f v then 1 else 0
  have split (b : Bool) : (∑ u, ∑ v, if G.Adj u v ∧ (add b) u = (add b) v then 1 else 0 : ℕ) = (∑ u, ∑ v, if (G.comap x.succAbove).Adj u v ∧ f u = f v then 1 else 0 : ℕ) + 2 * count b := by
    rw [split_symmetric (fun u v => if G.Adj u v ∧ add b u = add b v then 1 else 0) _ _ x]
    · rw [Fin.sum_univ_succAbove (fun u => if G.Adj x u ∧ add b x = add b u then 1 else 0) x]
      simp [SimpleGraph.comap_adj, add, count]
    · intro i j
      simp only [G.adj_comm i j, @eq_comm Bool (add b i) (add b j)]
    · simp
  have balance : count false + count true = (∑ j, if G.Adj x j then 1 else 0 : ℕ) := by
    unfold count
    rw [← sum_add_distrib, Fin.sum_univ_succAbove (fun v => if G.Adj x v then 1 else 0) x]
    simp only [SimpleGraph.irrefl, if_false, zero_add]
    apply sum_congr rfl
    intro v _
    cases f v <;> by_cases ha : G.Adj x (x.succAbove v) <;> simp [ha]
  by_cases h : count false ≤ (∑ j, if G.Adj x j then 1 else 0 : ℕ) / 2
  · exact ⟨add false, by rw [split]; omega⟩
  · exact ⟨add true, by rw [split]; omega⟩

theorem sparse25
    (small : ∀ H : SimpleGraph (Fin 23), H.CliqueFree 3 → (∑ u, ∑ v, if H.Adj u v then 1 else 0 : ℕ) ≤ 198 →
      ∃ f : Fin 23 → Bool, (∑ u, ∑ v, if H.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 38)
    (G : SimpleGraph (Fin 25)) (hG : G.CliqueFree 3) (hm : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 198) :
    ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  let E {n : ℕ} (A : SimpleGraph (Fin n)) : ℕ :=
    ∑ u, ∑ v, if A.Adj u v then 1 else 0
  let D {n : ℕ} (A : SimpleGraph (Fin n)) (x : Fin n) : ℕ :=
    ∑ j, if A.Adj x j then 1 else 0
  let L {n : ℕ} (A : SimpleGraph (Fin n)) (f : Fin n → Bool) : ℕ :=
    ∑ u, ∑ v, if A.Adj u v ∧ f u = f v then 1 else 0
  change E G ≤ 198 at hm
  obtain ⟨x,hx⟩ : ∃ x, D G x ≤ 7 := small_row (k:=7) G (show E G < 25*8 by omega)
  let H : SimpleGraph (Fin 24) := G.comap x.succAbove
  have m : E G = E H + 2 * D G x := mass_remove G x
  have pick : ∃ y, D G x / 2 + D H y / 2 ≤ 6 := by
    by_cases hx4 : 4 ≤ D G x
    · obtain ⟨y,hy⟩ : ∃ y, D H y ≤ 7 := small_row (k:=7) H (show E H < 24*8 by omega)
      exact ⟨y,by omega⟩
    · obtain ⟨y,hy⟩ : ∃ y, D H y ≤ 8 := small_row (k:=8) H (show E H < 24*9 by omega)
      exact ⟨y,by omega⟩
  obtain ⟨y,hy⟩ := pick
  let K : SimpleGraph (Fin 23) := H.comap y.succAbove
  have my : E H = E K + 2 * D H y := mass_remove H y
  obtain ⟨f,hf⟩ : ∃ f, L K f ≤ 38 := small K (free_remove H y (free_remove G x hG))
    (show E K ≤ 198 by omega)
  obtain ⟨g,hg⟩ : ∃ g, L H g ≤ L K f + 2 * (D H y / 2) := extend H y f
  obtain ⟨k,hk⟩ : ∃ k, L G k ≤ L H g + 2 * (D G x / 2) := extend G x g
  exact ⟨k, show L G k ≤ 50 by omega⟩

theorem independent_pair {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V]
    (u v : V) (hne : v ≠ u) (h : T → T → ℕ) :
    (∑ s : V → T, h (s u) (s v)) * Fintype.card T ^ 2 =
      Fintype.card (V → T) * ∑ i, ∑ j, h i j := by
  let v' : {i : V // i ≠ u} := ⟨v,hne⟩
  let R := ({i : {i : V // i ≠ u} // i ≠ v'} → T)
  let e : (V → T) ≃ T × (T × R) := (Equiv.funSplitAt u T).trans
    (Equiv.prodCongr (Equiv.refl T) (Equiv.funSplitAt v' T))
  have s := e.sum_comp (fun a => h a.1 a.2.1)
  change (∑ s : V → T, h (s u) (s v)) = _ at s
  rw [s, Fintype.card_congr e]
  simp only [Fintype.sum_prod_type, sum_const, card_univ, smul_eq_mul,
    ← mul_sum, Fintype.card_prod]
  ring

theorem transpose_sum {V T : Type*} [Fintype V] [Fintype T]
    (h : V → V → T → T → ℕ) :
    (∑ u, ∑ v, ∑ i, ∑ j, h u v i j) =
    ∑ p : V × T, ∑ q : V × T, h p.1 q.1 p.2 q.2 := by
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]

theorem transversal {V T : Type*} [Fintype V] [Fintype T] [Nonempty T] [DecidableEq V]
    (G : SimpleGraph V) (c : V × T → Bool) (k : ℕ)
    (bound : (∑ p : V × T, ∑ q : V × T,
      if G.Adj p.1 q.1 ∧ c p = c q then 1 else 0) ≤ k * Fintype.card T ^ 2) :
    ∃ f : V → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ k := by
  let a (u v : V) (i j : T) : ℕ :=
    if G.Adj u v ∧ c (u,i) = c (v,j) then 1 else 0
  have pair (u v : V) :
      (∑ s : V → T, a u v (s u) (s v)) * Fintype.card T ^ 2 =
      Fintype.card (V → T) * ∑ i, ∑ j, a u v i j := by
    by_cases e : v = u
    · subst v
      simp [a]
    · exact independent_pair u v e _
  by_contra! bad
  have lb := sum_le_sum (s := (univ : Finset (V → T)))
    (fun s _ => show k+1 ≤ ∑ u, ∑ v, a u v (s u) (s v) from bad (fun u => c (u,s u)))
  change (∑ _s : V → T, (k+1)) ≤ ∑ s : V → T, ∑ u, ∑ v, a u v (s u) (s v) at lb
  simp only [sum_const, card_univ, smul_eq_mul] at lb
  have commute : (∑ s : V → T, ∑ u, ∑ v, a u v (s u) (s v)) =
      ∑ u, ∑ v, ∑ s : V → T, a u v (s u) (s v) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    rw [sum_comm]
  have scaled := Nat.mul_le_mul_right (Fintype.card T ^ 2) lb
  rw [commute] at scaled
  have total : (∑ u, ∑ v, ∑ s : V → T, a u v (s u) (s v)) * Fintype.card T ^ 2 =
      Fintype.card (V → T) * ∑ u, ∑ v, ∑ i, ∑ j, a u v i j := calc
    _ = ∑ u, ∑ v, (∑ s : V → T, a u v (s u) (s v)) * Fintype.card T ^ 2 := by
      simp only [← sum_mul]
    _ = _ := by simp only [pair, ← mul_sum]
  rw [total, transpose_sum a] at scaled
  change (∑ p : V × T, ∑ q : V × T, a p.1 q.1 p.2 q.2) ≤ _ at bound
  have impossible := scaled.trans (Nat.mul_le_mul_left _ bound)
  have pos1 : 0 < Fintype.card (V → T) := Fintype.card_pos
  have pos2 : 0 < Fintype.card T ^ 2 := pow_pos Fintype.card_pos _
  nlinarith only [impossible, Nat.mul_pos pos1 pos2]

theorem blow_free {V T : Type*} (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    (G.comap (Prod.fst : V × T → V)).CliqueFree 3 := by
  rw [SimpleGraph.cliqueFree_iff, isEmpty_iff] at *
  intro f
  let g := (SimpleGraph.Hom.comap (Prod.fst : V × T → V) G).comp f.toHom
  apply hG (g.toCopy ?_)
  intro i j h
  by_contra hn
  exact (g.map_rel' ((SimpleGraph.top_adj i j).2 hn)).ne h

theorem dense25
    (bcl : ∃ M : ℕ, ∀ t ≥ M, ∀ H : SimpleGraph (Fin 25 × Fin t),
      H.CliqueFree 3 →
      3197 * (25*t) * (25*t-1) ≤ 10000 * (∑ p, ∑ q, if H.Adj p q then 1 else 0 : ℕ) →
      ∃ c : Fin 25 × Fin t → Bool,
        (∑ p, ∑ q, if H.Adj p q ∧ c p = c q then 1 else 0 : ℕ) ≤ 50*t^2)
    (G : SimpleGraph (Fin 25)) (hG : G.CliqueFree 3)
    (hm : 200 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ)) :
    ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ 50 := by
  obtain ⟨M,large⟩ := bcl
  let t := M+1
  have : NeZero t := ⟨by dsimp [t]; omega⟩
  let H := G.comap (Prod.fst : Fin 25 × Fin t → Fin 25)
  have edges : (∑ p, ∑ q, if H.Adj p q then 1 else 0 : ℕ) =
      t^2 * (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) := by
    change (∑ p : Fin 25 × Fin t, ∑ q : Fin 25 × Fin t, if G.Adj p.1 q.1 then 1 else 0 : ℕ) = _
    rw [← transpose_sum (T:=Fin t) (fun u v _ _ => if G.Adj u v then 1 else 0)]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
    ring
  have threshold : 3197 * (25*t) * (25*t-1) ≤
      10000 * (∑ p, ∑ q, if H.Adj p q then 1 else 0 : ℕ) := by
    rw [edges]
    calc
      _ ≤ 3197 * (25*t) * (25*t) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ 10000 * (t^2 * 200) := by nlinarith [Nat.zero_le (t^2)]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)
  obtain ⟨c,hc⟩ := large t (by dsimp [t]; omega) H (blow_free G hG) threshold
  exact transversal G c 50 (by simpa only [H, SimpleGraph.comap_adj, Fintype.card_fin] using hc)

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2.H2 := by
  intro small large G hG _ _
  by_cases h : 200 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ)
  · exact dense25 large G hG h
  · have even := OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum G
    exact sparse25 small G hG (by omega)

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R3

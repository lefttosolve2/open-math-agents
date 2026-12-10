import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1

/- Three independent no-copy cases under the full retained counterexample context. Credit: @janusnode. -/
namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1
open SimpleGraph

def H1 : Prop :=
let B : List (ℕ × ℕ) := [(0,1),(0,11),(0,19),(1,2),(1,20),(2,3),(3,4),(3,12),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(12,13),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19)]
let F (n c : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v : Fin n => (u.val,v.val)∈B ∨
    ∃ i : Fin 12, u.val=(c/64^i.val)%64 ∧ v.val=(c/64^((i.val+1)%12))%64)
∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
G.Connected →
(∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
(∀ x, G.degree x = 3) →
(∀ x y, ∃ g : G ≃g G, g x = y) →
G.IsBipartite →
(∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
(¬ cycleGraph 4 ⊑ G) →
(¬ cycleGraph 6 ⊑ G) →
(¬ cycleGraph 8 ⊑ G) →
(¬ cycleGraph 10 ⊑ G) →
cycleGraph 12 ⊑ G →
(¬ cycleGraph 16 ⊑ G) →
(∀ v : V, ∃ c : (cycleGraph 12).Copy G, c 0 = v) →
(∀ c : (cycleGraph 12).Copy G, ∃ w : Fin 12 ↪ V,
(∀ i j, c i ≠ w j) ∧
(∀ i, G.Adj (c i) (w i)) ∧
(∀ i j : Fin 12, ¬ G.Adj (w i) (w j)) ∧
(∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
∀ i j : Fin 12, G.Adj u (w i) → G.Adj u (w j) → i = j)) →
(∀ c1 c2 : (cycleGraph 12).Copy G,
c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 → c1 3 = c2 3 → c1 4 = c2 4 →
c1 5 = c2 5 ∨ c1 11 = c2 11) →
Even (Fintype.card V) →
126 ≤ Fintype.card V →
(∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
(∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
(¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
(∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
(¬ ∀ c d : (cycleGraph 12).Copy G,
c 0 = d 0 → c 1 = d 1 → c 2 = d 2 → Set.range c = Set.range d) →
(∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
∃ c : (cycleGraph 12).Copy G, c 0=u ∧ c 1=v ∧ c 2=w) →
(¬(∃ A B : (cycleGraph 12).Copy G,
(∀ i : Fin 12, A i ∈ Set.range B ↔ i.val≤5) ∧
(∀ i : Fin 12, i.val≤5 → A i=B i))) →
(¬∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G) →
¬(F 29 0x4dc6da6585d6554040) ⊑ G

def H2 : Prop :=
let B : List (ℕ × ℕ) := [(0,1),(0,11),(0,19),(1,2),(1,20),(2,3),(3,4),(3,12),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(12,13),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19)]
let F (n c : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v : Fin n => (u.val,v.val)∈B ∨
    ∃ i : Fin 12, u.val=(c/64^i.val)%64 ∧ v.val=(c/64^((i.val+1)%12))%64)
∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
G.Connected →
(∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
(∀ x, G.degree x = 3) →
(∀ x y, ∃ g : G ≃g G, g x = y) →
G.IsBipartite →
(∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
(¬ cycleGraph 4 ⊑ G) →
(¬ cycleGraph 6 ⊑ G) →
(¬ cycleGraph 8 ⊑ G) →
(¬ cycleGraph 10 ⊑ G) →
cycleGraph 12 ⊑ G →
(¬ cycleGraph 16 ⊑ G) →
(∀ v : V, ∃ c : (cycleGraph 12).Copy G, c 0 = v) →
(∀ c : (cycleGraph 12).Copy G, ∃ w : Fin 12 ↪ V,
(∀ i j, c i ≠ w j) ∧
(∀ i, G.Adj (c i) (w i)) ∧
(∀ i j : Fin 12, ¬ G.Adj (w i) (w j)) ∧
(∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
∀ i j : Fin 12, G.Adj u (w i) → G.Adj u (w j) → i = j)) →
(∀ c1 c2 : (cycleGraph 12).Copy G,
c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 → c1 3 = c2 3 → c1 4 = c2 4 →
c1 5 = c2 5 ∨ c1 11 = c2 11) →
Even (Fintype.card V) →
126 ≤ Fintype.card V →
(∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
(∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
(¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
(∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
(¬ ∀ c d : (cycleGraph 12).Copy G,
c 0 = d 0 → c 1 = d 1 → c 2 = d 2 → Set.range c = Set.range d) →
(∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
∃ c : (cycleGraph 12).Copy G, c 0=u ∧ c 1=v ∧ c 2=w) →
(¬(∃ A B : (cycleGraph 12).Copy G,
(∀ i : Fin 12, A i ∈ Set.range B ↔ i.val≤5) ∧
(∀ i : Fin 12, i.val≤5 → A i=B i))) →
(¬∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G) →
¬(F 28 0x4d26da6585d6554040) ⊑ G

def H3 : Prop :=
let B : List (ℕ × ℕ) := [(0,1),(0,11),(0,19),(1,2),(1,20),(2,3),(3,4),(3,12),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(12,13),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19)]
let F (n c : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v : Fin n => (u.val,v.val)∈B ∨
    ∃ i : Fin 12, u.val=(c/64^i.val)%64 ∧ v.val=(c/64^((i.val+1)%12))%64)
∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
G.Connected →
(∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
(∀ x, G.degree x = 3) →
(∀ x y, ∃ g : G ≃g G, g x = y) →
G.IsBipartite →
(∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
(¬ cycleGraph 4 ⊑ G) →
(¬ cycleGraph 6 ⊑ G) →
(¬ cycleGraph 8 ⊑ G) →
(¬ cycleGraph 10 ⊑ G) →
cycleGraph 12 ⊑ G →
(¬ cycleGraph 16 ⊑ G) →
(∀ v : V, ∃ c : (cycleGraph 12).Copy G, c 0 = v) →
(∀ c : (cycleGraph 12).Copy G, ∃ w : Fin 12 ↪ V,
(∀ i j, c i ≠ w j) ∧
(∀ i, G.Adj (c i) (w i)) ∧
(∀ i j : Fin 12, ¬ G.Adj (w i) (w j)) ∧
(∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
∀ i j : Fin 12, G.Adj u (w i) → G.Adj u (w j) → i = j)) →
(∀ c1 c2 : (cycleGraph 12).Copy G,
c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 → c1 3 = c2 3 → c1 4 = c2 4 →
c1 5 = c2 5 ∨ c1 11 = c2 11) →
Even (Fintype.card V) →
126 ≤ Fintype.card V →
(∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
(∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
(¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
(∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
(¬ ∀ c d : (cycleGraph 12).Copy G,
c 0 = d 0 → c 1 = d 1 → c 2 = d 2 → Set.range c = Set.range d) →
(∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
∃ c : (cycleGraph 12).Copy G, c 0=u ∧ c 1=v ∧ c 2=w) →
(¬(∃ A B : (cycleGraph 12).Copy G,
(∀ i : Fin 12, A i ∈ Set.range B ↔ i.val≤5) ∧
(∀ i : Fin 12, i.val≤5 → A i=B i))) →
(¬∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G) →
¬(F 25 0x4d24503d85d6554040) ⊑ G

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 V G _ _ hconn hbridge hdeg hvt hbip hodd h4 h6 h8 h10 h12 h16 hvertex hcollar hprefix heven hsize hnp2 hnp hcentral hnuniq hcov h5 hn p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact h1 V G hconn hbridge hdeg hvt hbip hodd h4 h6 h8 h10 h12 h16 hvertex hcollar hprefix heven hsize hnp2 hnp hcentral hnuniq hcov h5 hn
  · exact h2 V G hconn hbridge hdeg hvt hbip hodd h4 h6 h8 h10 h12 h16 hvertex hcollar hprefix heven hsize hnp2 hnp hcentral hnuniq hcov h5 hn
  · exact h3 V G hconn hbridge hdeg hvt hbip hodd h4 h6 h8 h10 h12 h16 hvertex hcollar hprefix heven hsize hnp2 hnp hcentral hnuniq hcov h5 hn

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1

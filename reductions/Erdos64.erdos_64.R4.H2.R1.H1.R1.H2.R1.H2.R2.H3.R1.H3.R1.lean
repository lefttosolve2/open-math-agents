import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

/- Three independent finite seed exclusions and the checked normalization. Credit: @janusnode. -/
namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1
open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v=3) →
    (∀ x y, ∃ g : G ≃g G, g x=y) →
    G.IsBipartite →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 10 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    (∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
      Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e) →
    (¬(∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ c : (cycleGraph 12).Copy G, c 0=u ∧ c 1=v ∧ c 2=w)) →
    (¬ cycleGraph 32 ⊑ G) →
    (Nonempty ((SimpleGraph.fromRel (fun (u v : Fin 26) => (u.val,v.val) ∈ [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25)])).Copy G) ∨
      Nonempty ((SimpleGraph.fromRel (fun (u v : Fin 24) => (u.val,v.val) ∈ [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(13,14),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)])).Copy G) ∨
      Nonempty ((SimpleGraph.fromRel (fun (u v : Fin 24) => (u.val,v.val) ∈ [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)])).Copy G))

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v=3) →
    (∀ x y, ∃ g : G ≃g G, g x=y) →
    G.IsBipartite →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 10 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    (∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
      Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e) →
    (¬(∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ c : (cycleGraph 12).Copy G, c 0=u ∧ c 1=v ∧ c 2=w)) →
    (¬ cycleGraph 32 ⊑ G) →
    ¬ Nonempty ((SimpleGraph.fromRel (fun (u v : Fin 26) => (u.val,v.val) ∈ [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25)])).Copy G)

def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v=3) →
    (∀ x y, ∃ g : G ≃g G, g x=y) →
    G.IsBipartite →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 10 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    (∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
      Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e) →
    (¬(∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ c : (cycleGraph 12).Copy G, c 0=u ∧ c 1=v ∧ c 2=w)) →
    (¬ cycleGraph 32 ⊑ G) →
    ¬ Nonempty ((SimpleGraph.fromRel (fun (u v : Fin 24) => (u.val,v.val) ∈ [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(13,14),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)])).Copy G)

def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v=3) →
    (∀ x y, ∃ g : G ≃g G, g x=y) →
    G.IsBipartite →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 10 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    (∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
      Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e) →
    (¬(∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ c : (cycleGraph 12).Copy G, c 0=u ∧ c 1=v ∧ c 2=w)) →
    (¬ cycleGraph 32 ⊑ G) →
    ¬ Nonempty ((SimpleGraph.fromRel (fun (u v : Fin 24) => (u.val,v.val) ∈ [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)])).Copy G)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1.H3 := by
  intro hn hA hB hC V G _ _ hdeg hvt hbip h4 h6 h8 h10 h16 htriple hmissing
  classical
  by_contra hno32
  rcases hn V G hdeg hvt hbip h4 h6 h8 h10 h16 htriple hmissing hno32 with h | h | h
  · exact hA V G hdeg hvt hbip h4 h6 h8 h10 h16 htriple hmissing hno32 h
  · exact hB V G hdeg hvt hbip h4 h6 h8 h10 h16 htriple hmissing hno32 h
  · exact hC V G hdeg hvt hbip h4 h6 h8 h10 h16 htriple hmissing hno32 h

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1

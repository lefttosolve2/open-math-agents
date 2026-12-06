import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Support-count and shared-two-path cases of the girth-twelve branch

H1 is the direct unique-dodecagon-factor theorem, and H2 is the direct C32
closure for exactly two dodecagon supports through every vertex. H4 closes the
triple-support case when a two-edge path determines its dodecagon support.
H3 retains every original parent premise and assumes three distinct supports
through one vertex together with failure of that two-path uniqueness property.
Vertex transitivity supplies two supports everywhere when uniqueness fails;
in the absence of a triple, those two exhaust all supports.
The original parent geometry and attribution are retained from merged PR #174580.
The q1 arithmetic mechanism is attributed to Jonas Jakob Gebendorfer's
first-return theorem and numerical ledger in the separate H1 proof.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2

open SimpleGraph Finset Function

/-- The unique-support theorem with only its actual graph hypotheses. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x : V),
    (∀ v : V, ∃ c : (cycleGraph 12).Copy G, v ∈ Set.range c) →
    (∀ (c d : (cycleGraph 12).Copy G) (v : V),
      v ∈ Set.range c → v ∈ Set.range d → Set.range c = Set.range d) →
    (∀ v, G.degree v = 3) →
    (∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- The direct C32 theorem for exactly two dodecagon supports through every vertex. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V),
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    G.IsBipartite →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    (∀ x : V, ∃ c d : (cycleGraph 12).Copy G,
      x ∈ Set.range c ∧ x ∈ Set.range d ∧ Set.range c ≠ Set.range d ∧
      ∀ e : (cycleGraph 12).Copy G, x ∈ Set.range e →
        Set.range e = Set.range c ∨ Set.range e = Set.range d) →
    cycleGraph 32 ⊑ G


/-- The original girth-twelve branch with a triple and repeated two-path overlap. -/
def H3 : Prop :=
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
    (∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
      Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e) →
    (¬ ∀ c d : (cycleGraph 12).Copy G,
      c 0 = d 0 → c 1 = d 1 → c 2 = d 2 → Set.range c = Set.range d) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- Three supports force C32 when every two-edge path determines its support. -/
def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) →
    G.IsBipartite →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    (∀ c d : (cycleGraph 12).Copy G,
      c 0 = d 0 → c 1 = d 1 → c 2 = d 2 → Set.range c = Set.range d) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    (∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
      Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e) →
    cycleGraph 32 ⊑ G

/-- Automorphism transport preserves membership in a displayed cycle support. -/
lemma mem_transport_iff {V : Type*} {G : SimpleGraph V} (g : G ≃g G)
    (c : (cycleGraph 12).Copy G) (v : V) :
    g v ∈ Set.range (g.toCopy.comp c) ↔ v ∈ Set.range c := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, g.injective hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩

/-- Two distinct supports at one vertex transport to two distinct supports everywhere. -/
lemma two_supports_everywhere {V : Type*} {G : SimpleGraph V}
    (transitive : ∀ x y, ∃ g : G ≃g G, g x = y)
    (v : V) (c d : (cycleGraph 12).Copy G)
    (hc : v ∈ Set.range c) (hd : v ∈ Set.range d) (hne : Set.range c ≠ Set.range d) :
    ∀ x : V, ∃ a b : (cycleGraph 12).Copy G,
      x ∈ Set.range a ∧ x ∈ Set.range b ∧ Set.range a ≠ Set.range b := by
  intro x
  obtain ⟨g, hg⟩ := transitive v x
  refine ⟨g.toCopy.comp c, g.toCopy.comp d, ?_, ?_, ?_⟩
  · rw [← hg]
    exact (mem_transport_iff g c v).mpr hc
  · rw [← hg]
    exact (mem_transport_iff g d v).mpr hd
  · intro he
    apply hne
    ext z
    rw [← mem_transport_iff g c z, ← mem_transport_iff g d z, he]

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1.H2 := by
  intro hq1 hq2 hthree hq4 V G _ _ hconn hbridge hdeg htrans hbip hodd h4 h6 h8 h10 h12 h16
    hcover hcollar hoverlap heven hsize hpow hprime hinvol
  classical
  obtain ⟨x⟩ := hconn.nonempty
  have hcover' : ∀ v : V, ∃ c : (cycleGraph 12).Copy G, v ∈ Set.range c := by
    intro v
    obtain ⟨c, hc⟩ := hcover v
    exact ⟨c, 0, hc⟩
  by_cases hunique : ∀ (c d : (cycleGraph 12).Copy G) (v : V),
      v ∈ Set.range c → v ∈ Set.range d → Set.range c = Set.range d
  · exact hq1 V G x hcover' hunique hdeg hodd h4 h6 h8 h10
  · push_neg at hunique
    obtain ⟨c, d, v, hc, hd, hne⟩ := hunique
    have hpairs := two_supports_everywhere htrans v c d hc hd hne
    by_cases htriple : ∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
        v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
        Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e
    · by_cases hpath : ∀ c d : (cycleGraph 12).Copy G,
          c 0 = d 0 → c 1 = d 1 → c 2 = d 2 → Set.range c = Set.range d
      · have hc32 := hq4 V G hdeg hbip h4 h6 h8 h10 hpath htrans htriple
        exact ⟨5, by decide, by simpa using hc32⟩
      · exact hthree V G hconn hbridge hdeg htrans hbip hodd h4 h6 h8 h10 h12 h16 hcover
          hcollar hoverlap heven hsize hpow hprime hinvol htriple hpath
    · have htwo : ∀ y : V, ∃ a b : (cycleGraph 12).Copy G,
          y ∈ Set.range a ∧ y ∈ Set.range b ∧ Set.range a ≠ Set.range b ∧
          ∀ e : (cycleGraph 12).Copy G, y ∈ Set.range e →
            Set.range e = Set.range a ∨ Set.range e = Set.range b := by
        intro y
        obtain ⟨a, b, ha, hb, hab⟩ := hpairs y
        refine ⟨a, b, ha, hb, hab, ?_⟩
        intro e he
        by_cases hea : Set.range e = Set.range a
        · exact Or.inl hea
        · right
          by_contra heb
          exact htriple ⟨y, a, b, e, ha, hb, he, hab,
            (fun h => hea h.symm), (fun h => heb h.symm)⟩
      have hc32 := hq2 V G x hdeg htrans hbip h4 h6 h8 h10 htwo
      exact ⟨5, by decide, by simpa using hc32⟩

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2

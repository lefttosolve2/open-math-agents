import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Graph-closure compactification of the embedding space

Source: https://mathoverflow.net/questions/503433

For the infinite closed subset K of the Cantor set and the sphere S²,
take the closure of the graphs of the embeddings in the compact
Vietoris hyperspace of nonempty compact subsets of K × S². We prove the
construction for any nonempty compact metric domain and compact metric
target. A continuous injection from a compact space to a Hausdorff
space is an embedding, so these are the requested embedding spaces.
The graph map retains the compact-open topology.

The formula for push acts on each point (x,y) by (x,h(y)).
We verify joint continuity even for arbitrary continuous maps in the
ambient hyperspace. For homeomorphisms it restricts to the graph closure
and extends postcomposition. The subtype of bijective continuous maps
has exactly the compact-open topology on the homeomorphism group.
-/

open Set Topology TopologicalSpace

namespace OMA.S_mo_503433

variable {K S : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K]
  [MetricSpace S] [CompactSpace S]

abbrev Emb (K S : Type*) [TopologicalSpace K] [TopologicalSpace S] :=
  {f : C(K, S) // Function.Injective f}

noncomputable def graph (f : C(K, S)) : NonemptyCompacts (K × S) :=
  (⟨⟨Set.univ, isCompact_univ⟩, Set.univ_nonempty⟩ : NonemptyCompacts K).map (fun x => (x, f x))
    (continuous_id.prodMk f.continuous)

def push (h : C(S, S)) (s : NonemptyCompacts (K × S)) : NonemptyCompacts (K × S) :=
  s.map (fun p => (p.1, h p.2)) (continuous_fst.prodMk (h.continuous.comp continuous_snd))

def compactification : Set (NonemptyCompacts (K × S)) :=
  closure (range (fun f : Emb K S => graph f.val))

theorem main :
    (∀ (K S : Type) [MetricSpace K] [CompactSpace K] [Nonempty K]
      [MetricSpace S] [CompactSpace S],
        IsEmbedding (fun f : Emb K S => graph f.val) ∧
        IsCompact (compactification (K := K) (S := S)) ∧
        Continuous (fun p : C(S, S) × NonemptyCompacts (K × S) => push p.1 p.2) ∧
        (∀ h : C(S, S), Function.Bijective h →
          MapsTo (push h) (compactification (K := K) (S := S)) compactification) ∧
        (∀ (h : C(S, S)) (f : Emb K S), push h (graph f.val) = graph (h.comp f.val)) ∧
        (∀ c : NonemptyCompacts (K × S), push (ContinuousMap.id S) c = c) ∧
        ∀ (h j : C(S, S)) (c : NonemptyCompacts (K × S)),
          push (h.comp j) c = push h (push j c)) := by
  sorry

end OMA.S_mo_503433

import OMAReductions.R_opg_the_circular_embedding_conjecture_R1_H2_R1
import Mathlib

/-!
The complete bipartite graph with two hubs has quadrilateral faces indexed by
consecutive rim vertices in a cyclic order. A rim vertex has a two-edge link,
and each hub link is the cycle of rim indices. Transporting this construction
leaves the other graphs with a degree-two vertex and the minimum-degree-three case.
-/

namespace OMA.R_opg_the_circular_embedding_conjecture_R1_H2_R1_H2_R1

open SimpleGraph Relation OMA.S_opg_the_circular_embedding_conjecture

private abbrev Bip (n : ℕ) := completeBipartiteGraph Bool (Fin n)
private abbrev Vertex (n : ℕ) := Bool ⊕ Fin n
private abbrev hub {n : ℕ} (b : Bool) : Vertex n := Sum.inl b
private abbrev rim {n : ℕ} (i : Fin n) : Vertex n := Sum.inr i
private abbrev spoke {n : ℕ} (b : Bool) (i : Fin n) : Sym2 (Vertex n) := s(hub b, rim i)

private lemma spoke_eq {n : ℕ} {b c : Bool} {i j : Fin n} :
    spoke b i = spoke c j ↔ b = c ∧ i = j := by
  simp

private def face {n : ℕ} (i : Fin n) : Σ u, (Bip n).Walk u u :=
  ⟨hub false, .cons (v := rim i) (Or.inl ⟨rfl, rfl⟩)
    (.cons (v := hub true) (Or.inr ⟨rfl, rfl⟩)
      (.cons (v := rim (finRotate n i)) (Or.inl ⟨rfl, rfl⟩)
        (.cons (Or.inr ⟨rfl, rfl⟩) .nil)))⟩

private lemma in_face {n : ℕ} (b : Bool) (i j : Fin n) :
    spoke b i ∈ (face j).2.edges ↔ i = j ∨ i = finRotate n j := by
  have hrev (c : Bool) (k : Fin n) : s(rim k, hub c) = spoke c k := Sym2.eq_swap
  change spoke b i ∈ [spoke false j, s(rim j, hub true), spoke true (finRotate n j),
    s(rim (finRotate n j), hub false)] ↔ _
  cases b <;> simp [hrev, or_comm]

private lemma rot_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  have hi : i ∈ (finRotate n).support := by rw [support_finRotate_of_le hn]; simp
  exact Equiv.Perm.mem_support.mp hi

private lemma face_cycle {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : (face i).2.IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by change 3 ≤ 4; decide⟩
  have hne : i ≠ finRotate n i := (rot_ne hn i).symm
  rw [Walk.isPath_def]
  change ([rim i, hub true, rim (finRotate n i), hub false] : List (Vertex n)).Nodup
  simpa using hne

private lemma edge_spoke {n : ℕ} {e : Sym2 (Vertex n)} (he : e ∈ (Bip n).edgeSet) :
    ∃ b i, e = spoke b i := by
  refine Sym2.ind (fun x y he => ?_) e he
  rcases x with b | i <;> rcases y with c | j
  · simp [Bip, completeBipartiteGraph] at he
  · exact ⟨b, j, rfl⟩
  · exact ⟨c, i, Sym2.eq_swap⟩
  · simp [Bip, completeBipartiteGraph] at he

private lemma hub_link {n : ℕ} (hn : 2 ≤ n) (b : Bool) (i j : Fin n) :
    ReflTransGen (CornerAdj face (hub b)) (spoke b i) (spoke b j) := by
  obtain ⟨k, rfl⟩ := (isCycle_finRotate_of_le hn).exists_pow_eq
    (rot_ne hn i) (rot_ne hn j)
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    let t := (finRotate n ^ k) i
    exact ih.tail ⟨t, fun h => rot_ne hn t ((spoke_eq.mp h).2.symm),
      by simp [spoke], by simp [spoke], (in_face b t t).mpr (Or.inl rfl),
      (in_face b _ t).mpr (Or.inr rfl)⟩

private lemma bip_embeds {n : ℕ} (hn : 2 ≤ n) : HasCircularEmbedding (Bip n) := by
  refine ⟨n, face, face_cycle hn, ?_, ?_⟩
  · intro e he
    obtain ⟨b, i, rfl⟩ := edge_spoke he
    have hset : {j : Fin n | spoke b i ∈ (face j).2.edges} = {i, (finRotate n).symm i} := by
      ext j
      simp only [Set.mem_ofPred_eq, in_face, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact or_congr eq_comm (eq_comm.trans (finRotate n).eq_symm_apply.symm)
    rw [hset]
    apply Set.ncard_pair
    intro hi
    apply rot_ne hn i
    nth_rw 1 [hi]
    exact (finRotate n).apply_symm_apply i
  · intro v e he f hf hve hvf
    obtain ⟨b, i, rfl⟩ := edge_spoke he
    obtain ⟨c, j, rfl⟩ := edge_spoke hf
    rcases v with a | t
    · simp [spoke, Sym2.mem_iff] at hve hvf
      subst b
      subst c
      exact hub_link hn a i j
    · simp [spoke, Sym2.mem_iff] at hve hvf
      subst i
      subst j
      by_cases h : b = c
      · subst c
        exact .refl
      · exact .single ⟨t, fun h' => h (spoke_eq.mp h').1, by simp [spoke], by simp [spoke],
          (in_face b t t).mpr (Or.inl rfl), (in_face c t t).mpr (Or.inl rfl)⟩

private lemma transport {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (iso : G ≃g H)
    (hg : HasCircularEmbedding G) : HasCircularEmbedding H := by
  obtain ⟨k, f, hcyc, he, hlink⟩ := hg
  let ff : Fin k → Σ u, H.Walk u u := fun i => ⟨iso (f i).1, (f i).2.map iso.toHom⟩
  have m_inj : Function.Injective (Sym2.map iso) := Sym2.map.injective iso.injective
  have m_mem (i : Fin k) (e : Sym2 V) :
      Sym2.map iso e ∈ (ff i).2.edges ↔ e ∈ (f i).2.edges := by
    simp [ff, Walk.edges_map, List.mem_map, m_inj.eq_iff]
  have m_surj : Function.Surjective (Sym2.map iso) := by
    intro e
    refine Sym2.ind (fun x y => ?_) e
    obtain ⟨u, rfl⟩ := iso.surjective x
    obtain ⟨v, rfl⟩ := iso.surjective y
    exact ⟨s(u, v), rfl⟩
  have m_v (v : V) (e : Sym2 V) : iso v ∈ Sym2.map iso e ↔ v ∈ e := by
    simp [Sym2.mem_map, iso.injective.eq_iff]
  refine ⟨k, ff, fun i => (hcyc i).map iso.injective, ?_, ?_⟩
  · intro e h
    obtain ⟨ee, rfl⟩ := m_surj e
    have hset : {i : Fin k | Sym2.map iso ee ∈ (ff i).2.edges} = {i | ee ∈ (f i).2.edges} :=
      Set.ext fun i => m_mem i ee
    rw [hset]
    exact he ee (iso.map_mem_edgeSet_iff.mp h)
  · intro v e hₑ g h₉ hve hvg
    obtain ⟨vv, rfl⟩ := iso.surjective v
    obtain ⟨ee, rfl⟩ := m_surj e
    obtain ⟨gg, rfl⟩ := m_surj g
    have h := hlink vv ee (iso.map_mem_edgeSet_iff.mp hₑ) gg (iso.map_mem_edgeSet_iff.mp h₉)
      ((m_v vv ee).mp hve) ((m_v vv gg).mp hvg)
    clear hₑ h₉ hve hvg
    induction h with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      obtain ⟨i, hne, hvb, hvc, hb, hc⟩ := hbc
      exact ih.tail ⟨i, m_inj.ne hne, (m_v _ _).mpr hvb, (m_v _ _).mpr hvc,
        (m_mem _ _).mpr hb, (m_mem _ _).mpr hc⟩

/-- The remaining graphs with a degree-two vertex. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 4 ≤ n → TwoConnected G →
    (∀ v, 2 ≤ (G.neighborSet v).ncard) → (∃ v, 3 ≤ (G.neighborSet v).ncard) →
    (∃ v, (G.neighborSet v).ncard = 2) →
    (¬ ∃ m ≥ 2, Nonempty (completeBipartiteGraph Bool (Fin m) ≃g G)) →
    HasCircularEmbedding G

/-- Graphs of minimum degree at least three. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 4 ≤ n → TwoConnected G →
    (∀ v, 3 ≤ (G.neighborSet v).ncard) → HasCircularEmbedding G

theorem main : H1 → H2 → OMA.R_opg_the_circular_embedding_conjecture_R1_H2_R1.H2 := by
  classical
  intro h1 h2 n G hn hc hm hbranch
  by_cases hb : ∃ m ≥ 2, Nonempty (completeBipartiteGraph Bool (Fin m) ≃g G)
  · obtain ⟨m, hlen, ⟨iso⟩⟩ := hb
    exact transport iso (bip_embeds hlen)
  · by_cases hdeg : ∃ v, (G.neighborSet v).ncard = 2
    · exact h1 n G hn hc hm hbranch hdeg hb
    · apply h2 n G hn hc
      intro v
      have hn2 := hm v
      have hne : (G.neighborSet v).ncard ≠ 2 := fun he => hdeg ⟨v, he⟩
      omega

end OMA.R_opg_the_circular_embedding_conjecture_R1_H2_R1_H2_R1

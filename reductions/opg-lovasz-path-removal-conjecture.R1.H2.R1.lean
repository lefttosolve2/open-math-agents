import OMAReductions.R_opg_lovasz_path_removal_conjecture_R1

-- Reduction opg-lovasz-path-removal-conjecture.R1.H2.R1 of step opg-lovasz-path-removal-conjecture.R1.H2
-- Credit: @para1lel

namespace OMA.R_opg_lovasz_path_removal_conjecture_R1_H2_R1

open SimpleGraph OMA.S_opg_lovasz_path_removal_conjecture

-- Shortest-walk lemmas from reductions/opg-lovasz-path-removal-conjecture.R1.lean.
private lemma exists_walk_le_of_mem_support {V : Type} {G : SimpleGraph V} :
    ∀ {a b : V} (r : G.Walk a b) {z : V}, z ∈ r.support →
      ∃ q : G.Walk z b, q.length ≤ r.length
  | _, _, .nil, z, hz => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨.nil, le_refl 0⟩
  | a, b, .cons h r', z, hz => by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact ⟨.cons h r', le_refl _⟩
    · obtain ⟨q, hq⟩ := exists_walk_le_of_mem_support r' hz'
      refine ⟨q, ?_⟩
      rw [SimpleGraph.Walk.length_cons]
      omega

private lemma isInducedPath_of_min_length {V : Type} {G : SimpleGraph V} :
    ∀ {x y : V} (p : G.Walk x y),
      (∀ q : G.Walk x y, p.length ≤ q.length) → IsInducedPath p
  | x, _, .nil, _ => by
    refine ⟨SimpleGraph.Walk.IsPath.nil, ?_⟩
    intro u hu v hv huv
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu hv
    rw [hu, hv] at huv
    exact absurd huv (G.loopless.irrefl x)
  | x, y, @SimpleGraph.Walk.cons _ _ _ w _ hadj p', hmin => by
    have hmin' : ∀ q' : G.Walk w y, p'.length ≤ q'.length := by
      intro q'
      have h := hmin (.cons hadj q')
      simp only [SimpleGraph.Walk.length_cons] at h
      omega
    have hp' : IsInducedPath p' := isInducedPath_of_min_length p' hmin'
    have hx_not_mem : x ∉ p'.support := by
      intro hx_mem
      obtain ⟨q, hq⟩ := exists_walk_le_of_mem_support p' hx_mem
      have h := hmin q
      rw [SimpleGraph.Walk.length_cons] at h
      omega
    refine ⟨SimpleGraph.Walk.IsPath.cons hp'.1 hx_not_mem, ?_⟩
    intro u hu v hv huv
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu hv
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
    have hfirst_step : ∀ {z : V}, z ∈ p'.support → G.Adj x z → s(x, z) = s(x, w) := by
      intro z hz hxz
      cases p' with
      | nil =>
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        rw [hz]
      | cons h₂ p'' =>
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz''
        · rfl
        · exfalso
          obtain ⟨q'', hq''⟩ := exists_walk_le_of_mem_support p'' hz''
          have hshort := hmin (.cons hxz q'')
          simp only [SimpleGraph.Walk.length_cons] at hshort
          omega
    rcases hu with rfl | hu'
    · rcases hv with rfl | hv'
      · exact absurd huv (G.loopless.irrefl _)
      · exact Or.inl (hfirst_step hv' huv)
    · rcases hv with rfl | hv'
      · refine Or.inl ?_
        rw [Sym2.eq_swap]
        exact hfirst_step hu' huv.symm
      · exact Or.inr (hp'.2 u hu' v hv' huv)

private lemma connectivity_delete {V : Type} [Fintype V] {G : SimpleGraph V}
    {r k : ℕ} (hG : IsKConnected G r) (S : Finset V) (hS : k + S.card ≤ r) :
    IsKConnected (G.induce (↑S : Set V)ᶜ) k := by
  classical
  obtain ⟨hsize, hdel⟩ := hG
  rw [Nat.card_eq_fintype_card] at hsize
  refine ⟨?_, ?_⟩
  · have hcard : Fintype.card (↥(↑S : Set V)) = S.card :=
      Fintype.card_of_subtype S (fun _ => Iff.rfl)
    rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, hcard]
    omega
  · intro T hT
    let A := (↑S : Set V)ᶜ
    let U : Finset V := S ∪ T.map (Function.Embedding.subtype (· ∈ A))
    have hU : U.card < r := by
      have hab : U.card ≤ S.card + T.card := by
        simpa only [U, Finset.card_map] using
          (Finset.card_union_le (s := S) (t := T.map (Function.Embedding.subtype (· ∈ A))))
      omega
    have hmem {v : A} : v.val ∈ U ↔ v.val ∈ S ∨ v ∈ T := by
      simp only [U, Finset.mem_union, Finset.mem_map]
      refine or_congr_right ⟨?_, fun h => ⟨v, h, rfl⟩⟩
      rintro ⟨w, hw, he⟩
      exact Subtype.ext he ▸ hw
    let e : ↥(↑U : Set V)ᶜ ≃ ↥(↑T : Set A)ᶜ :=
      { toFun := fun v =>
          let a : A := ⟨v, fun hs => v.2 (Finset.mem_union_left _ hs)⟩
          ⟨a, fun ht => v.2 (hmem.mpr (Or.inr ht))⟩
        invFun := fun v => ⟨v.val, fun hu => (hmem.mp hu).elim v.val.2 v.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
    let iso : G.induce (↑U : Set V)ᶜ ≃g (G.induce A).induce (↑T : Set A)ᶜ :=
      { toEquiv := e, map_rel_iff' := Iff.rfl }
    exact iso.connected_iff.mp (hdel U hU)

/-- The remaining distant pairs for vertex connectivity three. -/
def H1 : Prop :=
  ∃ r : ℕ, 6 ≤ r ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsKConnected G r → ∀ x y : Fin n, x ≠ y →
      (∀ p : G.Walk x y, r ≤ 3 + p.length) →
      ∃ p : G.Walk x y, IsInducedPath p ∧ IsKConnected (G.induce {v | v ∉ p.support}) 3

/-- The remaining distant pairs for vertex connectivity at least four. -/
def H2 : Prop :=
  ∃ f : ℕ → ℕ, ∀ k : ℕ, 4 ≤ k → k + 3 ≤ f k ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsKConnected G (f k) → ∀ x y : Fin n, x ≠ y →
      (∀ p : G.Walk x y, f k ≤ k + p.length) →
      ∃ p : G.Walk x y, IsInducedPath p ∧ IsKConnected (G.induce {v | v ∉ p.support}) k

theorem main : H1 → H2 → OMA.R_opg_lovasz_path_removal_conjecture_R1.H2 := by
  classical
  rintro ⟨r, _, h₃⟩ ⟨f, hf⟩
  let F (k : ℕ) := if k = 3 then r else f k
  refine ⟨F, ?_⟩
  intro k hk n G hG x y hxy
  by_cases hfar : ∀ p : G.Walk x y, F k ≤ k + p.length
  · by_cases he : k = 3
    · subst k
      exact h₃ n G (by simpa [F] using hG) x y hxy (by simpa [F] using hfar)
    · exact (hf k (by omega)).2 n G (by simpa [F, he] using hG) x y hxy
        (by simpa [F, he] using hfar)
  · push Not at hfar
    obtain ⟨q, hq⟩ := hfar
    have hex : ∃ m : ℕ, ∃ w : G.Walk x y, w.length = m := ⟨q.length, q, rfl⟩
    obtain ⟨p, hp⟩ := Nat.find_spec hex
    have hmin (w : G.Walk x y) : p.length ≤ w.length := by
      rw [hp]
      exact Nat.find_min' hex ⟨w, rfl⟩
    have hbudget : k + p.support.toFinset.card ≤ F k := by
      have hc := p.support.toFinset_card_le
      rw [Walk.length_support] at hc
      have hle := hmin q
      omega
    have hsame : (↑p.support.toFinset : Set (Fin n))ᶜ = {v | v ∉ p.support} := by
      ext v
      simp
    refine ⟨p, isInducedPath_of_min_length p hmin, ?_⟩
    rw [← hsame]
    exact connectivity_delete hG p.support.toFinset hbudget

end OMA.R_opg_lovasz_path_removal_conjecture_R1_H2_R1

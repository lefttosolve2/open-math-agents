import OMAStatements.S_mo_338642

namespace MO338642Proof

open SimpleGraph OMA.S_mo_338642

variable {V : Type} {G : SimpleGraph V}

lemma pivot_map {Γ : Subgroup (G ≃g G)} {v : V} (hv : IsPivot G Γ v) {γ : G ≃g G}
    (hγ : γ ∈ Γ) : IsPivot G Γ (γ v) := by
  intro w' hw'
  have hadj : G.Adj v (γ⁻¹ w') := by
    apply γ.map_rel_iff.1
    rwa [RelIso.apply_inv_self]
  obtain ⟨δ, hδ, hδv, hδw⟩ := hv _ hadj
  refine ⟨γ * δ * γ⁻¹, Γ.mul_mem (Γ.mul_mem hγ hδ) (Γ.inv_mem hγ), ?_, ?_⟩
  · simp only [RelIso.mul_apply, RelIso.inv_apply_self, hδv]
  · intro h
    apply hδw
    simp only [RelIso.mul_apply] at h
    have := congrArg (fun z => γ⁻¹ z) h
    simpa only [RelIso.inv_apply_self] using this

lemma double (hG : G.IsAcyclic) {Γ : Subgroup (G ≃g G)} {a b : V} (ha : IsPivot G Γ a)
    (q : G.Walk a b) (hq : q.IsPath) (hlen : 0 < q.length) :
    ∃ γ : G ≃g G, γ ∈ Γ ∧ ∃ Q : G.Walk b (γ b), Q.IsPath ∧ Q.length = 2 * q.length := by
  cases q with
  | nil => simp at hlen
  | @cons _ x _ hadj q' =>
    obtain ⟨γ, hγ, hγa, hγx⟩ := ha x hadj
    have hinj : Function.Injective (γ.toEmbedding.toHom) := γ.injective
    let Q2 : G.Walk a (γ b) := ((Walk.cons hadj q').map γ.toEmbedding.toHom).copy hγa rfl
    have hQ2 : Q2.IsPath := (Walk.isPath_copy _ _ _).2 (hq.map hinj)
    refine ⟨γ, hγ, (Walk.cons hadj q').reverse.append Q2, ?_, ?_⟩
    · rw [hG.isPath_iff_isChain, Walk.edges_append, List.isChain_append]
      refine ⟨(hG.isPath_iff_isChain _).1 hq.reverse, (hG.isPath_iff_isChain _).1 hQ2, ?_⟩
      intro e he f hf
      simp only [Q2, Walk.edges_reverse, Walk.edges_cons, Walk.edges_copy, Walk.edges_map,
        List.reverse_cons, List.getLast?_append, List.getLast?_singleton, List.map_cons,
        List.head?_cons, Option.mem_def, Option.some.injEq, Option.some_or] at he hf
      subst he; subst hf
      intro h
      rw [Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hγx h2.symm
      · exact hadj.ne (h2.trans hγa).symm
    · simp only [Q2, Walk.length_append, Walk.length_reverse, Walk.length_copy, Walk.length_map]
      omega

theorem solve : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsTree →
    ∀ (Γ : Subgroup (G ≃g G)) (u v : V), IsPivot G Γ u → IsPivot G Γ v → u = v := by
  intro V _ G hG Γ u v hu hv
  by_contra huv
  obtain ⟨p, hp, -⟩ := hG.existsUnique_path u v
  have key : ∀ k : ℕ, ∃ a b : V, IsPivot G Γ a ∧ IsPivot G Γ b ∧
      ∃ q : G.Walk a b, q.IsPath ∧ 2 ^ k ≤ q.length := by
    intro k
    induction k with
    | zero =>
      refine ⟨u, v, hu, hv, p, hp, ?_⟩
      have : p.length ≠ 0 := fun h => huv (Walk.eq_of_length_eq_zero h)
      simp only [pow_zero]; omega
    | succ k ih =>
      obtain ⟨a, b, ha, hb, q, hq, hlen⟩ := ih
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      obtain ⟨γ, hγ, Q, hQ, hQlen⟩ := double hG.isAcyclic ha q hq (by omega)
      exact ⟨b, γ b, hb, pivot_map hb hγ, Q, hQ, by rw [hQlen, pow_succ]; omega⟩
  obtain ⟨a, b, -, -, q, hq, hlen⟩ := key (Fintype.card V)
  have h1 := hq.length_lt
  have h2 : Fintype.card V < 2 ^ Fintype.card V := Nat.lt_two_pow_self
  omega

end MO338642Proof

theorem OMA.solution : type_of% @OMA.S_mo_338642.main := MO338642Proof.solve

import OMAStatements.S_mo_338642
import Mathlib

namespace P338642
open OMA.S_mo_338642 SimpleGraph

variable {V : Type} {G : SimpleGraph V}

theorem pivot_conj (Γ : Subgroup (G ≃g G)) (v : V) (hv : IsPivot G Γ v) (δ : G ≃g G)
    (hδ : δ ∈ Γ) : IsPivot G Γ (δ v) := by
  intro w hw
  have hw' : G.Adj v (δ.symm w) := by
    have := (δ.symm.map_adj_iff).2 hw
    simpa using this
  obtain ⟨γ, hγ, hγv, hγw⟩ := hv (δ.symm w) hw'
  refine ⟨δ * γ * δ⁻¹, Γ.mul_mem (Γ.mul_mem hδ hγ) (Γ.inv_mem hδ), ?_, ?_⟩
  · simp [RelIso.mul_apply, hγv]
  · intro h
    apply hγw
    have h2 : δ (γ (δ.symm w)) = w := h
    have := congrArg δ.symm h2
    simpa using this

theorem tree_dist_eq (hG : G.IsTree) {a b : V} (P : G.Walk a b) (hP : P.IsPath) :
    G.dist a b = P.length := by
  obtain ⟨p', hp', hlen⟩ := hG.isConnected.exists_path_of_dist a b
  have := (hG.existsUnique_path a b).unique hP hp'
  rw [← hlen, this]

end P338642

open OMA.S_mo_338642 P338642 SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_mo_338642.main := by
  classical
  intro V _ G hG Γ u v hu hv
  by_contra hne
  set S := (Finset.univ : Finset (V × V)).filter (fun x => IsPivot G Γ x.1 ∧ IsPivot G Γ x.2)
  have hSne : S.Nonempty := ⟨(u, v), by simp [S, hu, hv]⟩
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := S.exists_max_image (fun x => G.dist x.1 x.2) hSne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hab
  have huv : 0 < G.dist u v := by
    have hr := hG.isConnected.preconnected u v
    exact hr.pos_dist_of_ne hne
  have hd : G.dist u v ≤ G.dist a b := hmax (u, v) (by simp [S, hu, hv])
  have hab_ne : a ≠ b := by
    intro h; subst h; rw [SimpleGraph.dist_self] at hd; omega
  obtain ⟨p, hp, hplen⟩ := hG.isConnected.exists_path_of_dist a b
  cases p with
  | nil => exact hab_ne rfl
  | @cons _ w _ hadj q =>
    obtain ⟨γ, hγ, hγa, hγw⟩ := hab.1 w hadj
    let f : G →g G := γ.toRelEmbedding.toRelHom
    have hf : ∀ x, f x = γ x := fun x => rfl
    let P : G.Walk b (γ b) :=
      (Walk.cons hadj q).reverse.append (((Walk.cons hadj q).map f).copy (by rw [hf, hγa]) rfl)
    have hPpath : P.IsPath := by
      rw [hG.IsAcyclic.isPath_iff_isChain]
      simp only [P, Walk.edges_append, Walk.edges_reverse, Walk.edges_copy, Walk.edges_map,
        Walk.edges_cons]
      rw [List.isChain_append]
      have hc := (hG.IsAcyclic.isPath_iff_isChain _).1 hp
      simp only [Walk.edges_cons] at hc
      refine ⟨?_, ?_, ?_⟩
      · rw [List.isChain_reverse]
        exact hc.imp (fun x y h => Ne.symm h)
      · rw [List.isChain_map]
        refine hc.imp (fun x y h => ?_)
        intro he
        apply h
        exact Sym2.map.injective (f := f) (fun x y hxy => γ.injective hxy) he
      · intro x hx y hy
        simp only [List.getLast?_reverse, List.head?_cons, Option.mem_def,
          Option.some.injEq] at hx
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx hy
        intro he
        rw [Sym2.map_pair_eq, hf, hf, hγa] at he
        rcases Sym2.eq_iff.1 he with h | h
        · exact hγw h.2.symm
        · exact hadj.ne h.2.symm
    have hlenP : P.length = 2 * G.dist a b := by
      simp only [P, Walk.length_append, Walk.length_reverse, Walk.length_copy, Walk.length_map]
      rw [hplen]; ring
    have hdist := tree_dist_eq hG P hPpath
    have hpiv : IsPivot G Γ (γ b) := pivot_conj Γ b hab.2 γ hγ
    have := hmax (b, γ b) (by simp [S, hab.2, hpiv])
    simp only at this
    have hba : G.dist b a = G.dist a b := G.dist_comm
    have hpos : 0 < G.dist a b := by omega
    rw [hdist, hlenP] at this
    omega

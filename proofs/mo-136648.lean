import OMAStatements.S_mo_136648
import Mathlib



open OMA.S_mo_136648

namespace OMA.Aux_mo136648
open scoped Classical

section iso
variable {V W : Type*} {G : SimpleGraph V} {J : SimpleGraph W}

theorem edist_le_of_iso (e : G ≃g J) (u v : V) : J.edist (e u) (e v) ≤ G.edist u v := by
  by_cases h : G.edist u v = ⊤
  · simp [h]
  · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top h
    calc J.edist (e u) (e v) ≤ ((p.map e.toHom).length : ℕ∞) := SimpleGraph.edist_le _
      _ = G.edist u v := by rw [SimpleGraph.Walk.length_map, hp]

theorem iso_edist (e : G ≃g J) (u v : V) : J.edist (e u) (e v) = G.edist u v := by
  apply le_antisymm (edist_le_of_iso e u v)
  have := edist_le_of_iso e.symm (e u) (e v)
  simpa using this

theorem iso_dist (e : G ≃g J) (u v : V) : J.dist (e u) (e v) = G.dist u v := by
  simp [SimpleGraph.dist, iso_edist]

theorem iso_ediam (e : G ≃g J) : J.ediam = G.ediam := by
  rw [SimpleGraph.ediam_eq_iSup_iSup_edist, SimpleGraph.ediam_eq_iSup_iSup_edist,
    ← e.toEquiv.iSup_comp]
  congr 1; funext u
  rw [← e.toEquiv.iSup_comp]
  simp [iso_edist]

theorem iso_diam (e : G ≃g J) : J.diam = G.diam := by
  simp [SimpleGraph.diam, iso_ediam e]

theorem iso_neighborSet (e : G ≃g J) (v : V) : J.neighborSet (e v) = e '' G.neighborSet v := by
  ext w
  constructor
  · intro h
    refine ⟨e.symm w, ?_, by simp⟩
    have : J.Adj (e v) (e (e.symm w)) := by simpa using h
    simpa using (e.map_rel_iff.mp this)
  · rintro ⟨x, hx, rfl⟩
    exact e.map_rel_iff.mpr hx

theorem iso_ncard_neighborSet (e : G ≃g J) (v : V) :
    (J.neighborSet (e v)).ncard = (G.neighborSet v).ncard := by
  rw [iso_neighborSet, Set.ncard_image_of_injective _ e.injective]

end iso
end OMA.Aux_mo136648

open OMA.S_mo_136648

namespace OMA.Aux_mo136648
open scoped Classical

section act
variable {k : ℕ} {d : Fin k → ℕ}

instance instAct : MulAction (Equiv.Perm (Vertex d)) (Graph d) where
  smul σ G := G.comap σ.symm
  one_smul G := by ext u v; rfl
  mul_smul σ τ G := by ext u v; rfl

theorem smul_adj (σ : Equiv.Perm (Vertex d)) (G : Graph d) (u v : Vertex d) :
    (σ • G).Adj u v ↔ G.Adj (σ.symm u) (σ.symm v) := Iff.rfl

def isoAct (σ : Equiv.Perm (Vertex d)) (G : Graph d) : G ≃g σ • G where
  toEquiv := σ
  map_rel_iff' := by
    intro a b
    simp [smul_adj]

theorem isoAct_apply (σ : Equiv.Perm (Vertex d)) (G : Graph d) (v : Vertex d) :
    isoAct σ G v = σ v := rfl

def Gam (d : Fin k → ℕ) (rooted : Bool) : Subgroup (Equiv.Perm (Vertex d)) where
  carrier := {p | rooted = true → p (root d) = root d}
  mul_mem' := by
    intro a b ha hb h
    simp [Equiv.Perm.mul_apply, hb h, ha h]
  one_mem' := fun _ => rfl
  inv_mem' := by
    intro a ha h
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    exact (ha h).symm

theorem mem_Gam (rooted : Bool) (p : Equiv.Perm (Vertex d)) :
    p ∈ Gam d rooted ↔ (rooted = true → p (root d) = root d) := Iff.rfl

theorem isoClass_eq_orbit (rooted : Bool) (G : Graph d) :
    isoClass d rooted G = MulAction.orbit (Gam d rooted) G := by
  ext J
  constructor
  · rintro ⟨e, he⟩
    refine ⟨⟨e.toEquiv, he⟩, ?_⟩
    ext u v
    show G.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) ↔ J.Adj u v
    rw [← e.map_rel_iff]
    have h1 : e (e.toEquiv.symm u) = u := e.toEquiv.apply_symm_apply u
    have h2 : e (e.toEquiv.symm v) = v := e.toEquiv.apply_symm_apply v
    rw [h1, h2]
  · rintro ⟨⟨σ, hσ⟩, rfl⟩
    exact ⟨isoAct σ G, hσ⟩


theorem stab_iff (σ : Equiv.Perm (Vertex d)) (G : Graph d) :
    σ • G = G ↔ ∀ u v, G.Adj (σ u) (σ v) ↔ G.Adj u v := by
  constructor
  · intro h u v
    have := congrArg (fun H : Graph d => H.Adj (σ u) (σ v)) h
    simp only [smul_adj, Equiv.symm_apply_apply] at this
    exact this.symm.to_iff
  · intro h
    ext u v
    rw [smul_adj]
    have := h (σ.symm u) (σ.symm v)
    simpa using this.symm

theorem aut_eq (rooted : Bool) (G : Graph d) :
    automorphisms d rooted G = Nat.card (MulAction.stabilizer (Gam d rooted) G) := by
  unfold automorphisms
  rw [← Nat.card_coe_set_eq]
  symm
  refine Nat.card_congr
    { toFun := fun γ => ⟨(γ.1 : Equiv.Perm (Vertex d)), γ.1.2, ?_⟩
      invFun := fun p => ⟨⟨p.1, p.2.1⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := MulAction.mem_stabilizer_iff.mp γ.2
    exact (stab_iff _ _).mp h
  · apply MulAction.mem_stabilizer_iff.mpr
    exact (stab_iff _ _).mpr p.2.2
  · intro γ; rfl
  · intro p; rfl

end act
end OMA.Aux_mo136648

open OMA.S_mo_136648

namespace OMA.Aux_mo136648
open scoped Classical

section inv
variable {k : ℕ} {d : Fin k → ℕ}

theorem graphConditions_smul (trees : Bool) (cap : Option ℕ) (σ : Equiv.Perm (Vertex d))
    (G : Graph d) :
    graphConditions trees cap (σ • G) ↔ graphConditions trees cap G := by
  unfold graphConditions
  have hc := (isoAct σ G).connected_iff
  have ht := (isoAct σ G).isTree_iff
  have hd := iso_diam (isoAct σ G)
  have hnb : (∀ c, cap = some c → ∀ v, ((σ • G).neighborSet v).ncard ≤ c) ↔
      (∀ c, cap = some c → ∀ v, (G.neighborSet v).ncard ≤ c) := by
    constructor
    · intro h c hc v
      have h2 : ((σ • G).neighborSet (σ v)).ncard = (G.neighborSet v).ncard :=
        iso_ncard_neighborSet (isoAct σ G) v
      rw [← h2]
      exact h c hc (σ v)
    · intro h c hc v
      have h2 : ((σ • G).neighborSet (σ (σ.symm v))).ncard = (G.neighborSet (σ.symm v)).ncard :=
        iso_ncard_neighborSet (isoAct σ G) (σ.symm v)
      rw [Equiv.apply_symm_apply] at h2
      rw [h2]
      exact h c hc _
  rw [hnb, ← hc, hd]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun h => ht.mpr (h3 h), h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun h => ht.mp (h3 h), h4⟩

theorem profile_smul (σ : Equiv.Perm (Vertex d)) (G : Graph d) (r : Vertex d) :
    profile d (σ • G) (σ r) ↔ profile d G r := by
  unfold profile
  refine forall_congr' fun i => ?_
  have : {v : Vertex d | (σ • G).dist (σ r) v = i.val + 1} =
      σ '' {v : Vertex d | G.dist r v = i.val + 1} := by
    ext v
    constructor
    · intro h
      refine ⟨σ.symm v, ?_, by simp⟩
      have h2 : (σ • G).dist (σ r) (σ (σ.symm v)) = G.dist r (σ.symm v) :=
        iso_dist (isoAct σ G) r (σ.symm v)
      rw [Equiv.apply_symm_apply] at h2
      show G.dist r (σ.symm v) = _
      rw [← h2]; exact h
    · rintro ⟨x, hx, rfl⟩
      have h2 : (σ • G).dist (σ r) (σ x) = G.dist r x := iso_dist (isoAct σ G) r x
      show (σ • G).dist (σ r) (σ x) = _
      rw [h2]; exact hx
  rw [this, Set.ncard_image_of_injective _ σ.injective]

def Rset (rooted : Bool) (G : Graph d) : Set (Vertex d) :=
  {r | (rooted = true → r = root d) ∧ profile d G r}

theorem mem_Rset_smul (rooted : Bool) {σ : Equiv.Perm (Vertex d)} (hσ : σ ∈ Gam d rooted)
    (G : Graph d) (r : Vertex d) : σ r ∈ Rset rooted (σ • G) ↔ r ∈ Rset rooted G := by
  unfold Rset
  simp only [Set.mem_ofPred_eq, profile_smul]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h hr
    have := h hr
    have h0 := hσ hr
    exact σ.injective (this.trans h0.symm)
  · intro h hr
    rw [h hr]; exact hσ hr

theorem Rset_smul (rooted : Bool) {σ : Equiv.Perm (Vertex d)} (hσ : σ ∈ Gam d rooted)
    (G : Graph d) : Rset rooted (σ • G) = σ '' Rset rooted G := by
  ext r
  constructor
  · intro h
    refine ⟨σ.symm r, ?_, by simp⟩
    rw [← mem_Rset_smul rooted hσ]
    simpa using h
  · rintro ⟨x, hx, rfl⟩
    exact (mem_Rset_smul rooted hσ G x).mpr hx

theorem ncard_Rset_smul (rooted : Bool) {σ : Equiv.Perm (Vertex d)} (hσ : σ ∈ Gam d rooted)
    (G : Graph d) : (Rset rooted (σ • G)).ncard = (Rset rooted G).ncard := by
  rw [Rset_smul rooted hσ, Set.ncard_image_of_injective _ σ.injective]

def condT (rooted trees : Bool) (cap : Option ℕ) (G : Graph d) : Prop :=
  graphConditions trees cap G ∧ (Rset rooted G).Nonempty

def condX (trees : Bool) (cap : Option ℕ) (G : Graph d) : Prop :=
  graphConditions trees cap G ∧ fixedLayers d G

theorem condT_smul (rooted trees : Bool) (cap : Option ℕ) {σ : Equiv.Perm (Vertex d)}
    (hσ : σ ∈ Gam d rooted) (G : Graph d) :
    condT rooted trees cap (σ • G) ↔ condT rooted trees cap G := by
  unfold condT
  rw [graphConditions_smul]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨σ.symm r, ?_⟩
    rw [← mem_Rset_smul rooted hσ]
    simpa using hr
  · rintro ⟨r, hr⟩
    exact ⟨σ r, (mem_Rset_smul rooted hσ G r).mpr hr⟩

theorem orb_stab {H X : Type*} [Group H] [MulAction H X] (b : X) :
    Nat.card (MulAction.orbit H b) * Nat.card (MulAction.stabilizer H b) = Nat.card H := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup H b)

theorem aut_smul (rooted : Bool) {σ : Equiv.Perm (Vertex d)} (hσ : σ ∈ Gam d rooted)
    (G : Graph d) : automorphisms d rooted (σ • G) = automorphisms d rooted G := by
  rw [aut_eq, aut_eq]
  have h1 := orb_stab (H := Gam d rooted) (σ • G)
  have h2 := orb_stab (H := Gam d rooted) G
  have ho : MulAction.orbit (Gam d rooted) (σ • G) = MulAction.orbit (Gam d rooted) G := by
    apply MulAction.orbit_eq_iff.mpr
    exact ⟨⟨σ, hσ⟩, rfl⟩
  rw [ho] at h1
  have hfin : Finite (Graph d) := Finite.of_injective (fun G : Graph d => G.Adj) (fun _ _ h => SimpleGraph.ext h)
  have hpos : 0 < Nat.card (MulAction.orbit (Gam d rooted) G) := by
    have : Nonempty (MulAction.orbit (Gam d rooted) G) := ⟨⟨G, MulAction.mem_orbit_self G⟩⟩
    exact Nat.card_pos
  exact (Nat.eq_of_mul_eq_mul_left hpos (h2.trans h1.symm)).symm

end inv
end OMA.Aux_mo136648

open OMA.S_mo_136648

namespace OMA.Aux_mo136648
open scoped Classical

section lev
variable {k : ℕ} {d : Fin k → ℕ}

def lev (d : Fin k → ℕ) : Vertex d → Fin (k + 1) :=
  Sum.elim (fun _ => 0) (fun p => p.1.succ)

theorem lev_val (v : Vertex d) : ((lev d v : Fin (k + 1)) : ℕ) = level v := by
  cases v <;> simp [lev, level]

theorem lev_eq_zero_iff (v : Vertex d) : lev d v = 0 ↔ v = root d := by
  cases v with
  | inl u => simp [lev, root]
  | inr p => simp [lev, root, Fin.succ_ne_zero]

theorem card_lev_zero : Nat.card {v : Vertex d // lev d v = 0} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨root d, (lev_eq_zero_iff _).mpr rfl⟩⟩⟩
  rw [(lev_eq_zero_iff _).mp a.2, (lev_eq_zero_iff _).mp b.2]

theorem card_lev_succ (i : Fin k) : Nat.card {v : Vertex d // lev d v = i.succ} = d i := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (Finset.univ.filter fun v : Vertex d => lev d v = i.succ) =
      (Finset.univ : Finset (Fin (d i))).map
        ⟨fun x => (Sum.inr ⟨i, x⟩ : Vertex d), by intro a b h; simpa using h⟩ := by
    ext v
    rw [Finset.mem_filter, Finset.mem_map]
    rcases v with u | ⟨j, x⟩
    · simp [lev]
      exact (Fin.succ_ne_zero i).symm
    · simp [lev]
      constructor
      · intro h
        subst h
        exact ⟨x, rfl⟩
      · rintro ⟨y, hy⟩
        injection hy with h1
        injection h1 with h2 h3
        subst h2
        rfl
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem card_H : Nat.card {σ : Equiv.Perm (Vertex d) // lev d ∘ σ = lev d} = ∏ i, (d i).factorial := by
  rw [Nat.card_eq_fintype_card, DomMulAct.stabilizer_card, Fin.prod_univ_succ]
  simp only [← Nat.card_eq_fintype_card, card_lev_zero, card_lev_succ, Nat.factorial_one, one_mul]

end lev
end OMA.Aux_mo136648

open OMA.S_mo_136648

namespace OMA.Aux_mo136648
open scoped Classical

section bfs
variable {k : ℕ} {d : Fin k → ℕ}

theorem level_eq_zero_iff (v : Vertex d) : level v = 0 ↔ v = root d := by
  cases v with
  | inl u => simp [level, root]
  | inr p => simp [level, root]

theorem exists_pred (G : Graph d) (hG : G.Connected) {r v : Vertex d} {m : ℕ}
    (h : G.dist r v = m + 1) : ∃ u, G.Adj v u ∧ G.dist r u = m := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v r
  rw [SimpleGraph.dist_comm] at h
  cases p with
  | nil => simp only [SimpleGraph.Walk.length_nil] at hp; omega
  | cons hadj q =>
    rename_i u
    refine ⟨u, hadj, ?_⟩
    have h1 : G.dist u r ≤ q.length := SimpleGraph.dist_le q
    have hl : q.length = m := by simp only [SimpleGraph.Walk.length_cons] at hp; omega
    have h2 : G.dist v r ≤ G.dist v u + G.dist u r := hG.dist_triangle
    have h3 : G.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    rw [SimpleGraph.dist_comm]
    omega

theorem fixedLayers_of_dist (G : Graph d) (hG : G.Connected)
    (h : ∀ v, G.dist (root d) v = level v) : fixedLayers d G := by
  constructor
  · intro u v huv
    have := (huv.symm).diff_dist_adj (u := root d)
    rw [h, h] at this
    omega
  · intro v hv
    have hlv : level v ≠ 0 := fun h0 => hv ((level_eq_zero_iff v).mp h0)
    obtain ⟨m, hm⟩ : ∃ m, level v = m + 1 := ⟨level v - 1, by omega⟩
    obtain ⟨u, hadj, hu⟩ := exists_pred G hG (r := root d) (v := v) (m := m) (by rw [h]; exact hm)
    refine ⟨u, hadj, ?_⟩
    rw [h] at hu
    omega

theorem dist_of_fixedLayers (G : Graph d) (hG : G.Connected) (hf : fixedLayers d G)
    (v : Vertex d) : G.dist (root d) v = level v := by
  have hwalk : ∀ {u w : Vertex d} (p : G.Walk u w), level w ≤ level u + p.length := by
    intro u w p
    induction p with
    | nil => simp
    | cons h q ih =>
      rename_i a b c
      have := hf.1 b a h.symm
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have hup : ∀ n, ∀ v : Vertex d, level v = n → G.dist (root d) v ≤ n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      rw [(level_eq_zero_iff v).mp hv]
      simp
    | succ n ih =>
      intro v hv
      have hne : v ≠ root d := by
        intro h0
        have : level v = 0 := (level_eq_zero_iff v).mpr h0
        omega
      obtain ⟨u, hadj, hu⟩ := hf.2 v hne
      have h1 := ih u (by omega)
      have h2 : G.dist (root d) v ≤ G.dist (root d) u + G.dist u v := hG.dist_triangle
      have h3 : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
      omega
  apply le_antisymm (hup _ v rfl)
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist (root d) v
  have := hwalk p
  have h0 : level (root d) = 0 := by simp [root, level]
  omega

theorem ncard_level (i : Fin k) : {v : Vertex d | level v = i.val + 1}.ncard = d i := by
  rw [← Nat.card_coe_set_eq]
  rw [← card_lev_succ (d := d) i]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro v
  rw [Set.mem_ofPred_eq, Fin.ext_iff, lev_val]
  simp

theorem profile_root_of_fixedLayers (G : Graph d) (hG : G.Connected) (hf : fixedLayers d G) :
    profile d G (root d) := by
  intro i
  have : {v : Vertex d | G.dist (root d) v = i.val + 1} = {v : Vertex d | level v = i.val + 1} := by
    ext v
    simp only [Set.mem_ofPred_eq, dist_of_fixedLayers G hG hf v]
  rw [this, ncard_level]

end bfs
end OMA.Aux_mo136648

open OMA.S_mo_136648

namespace OMA.Aux_mo136648
open scoped Classical

theorem exists_perm_fiber {α ι : Type*} [Finite α] (f g : α → ι)
    (h : ∀ i, Nat.card {a // f a = i} = Nat.card {a // g a = i}) :
    ∃ σ : Equiv.Perm α, g ∘ σ = f := by
  have e : ∀ i, {a // f a = i} ≃ {a // g a = i} := fun i => Classical.choice (Finite.card_eq.mp (h i))
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)), ?_⟩
  funext a
  exact (e (f a) ⟨a, rfl⟩).2

theorem card_torsor {α ι : Type*} (f g : α → ι) (σ0 : Equiv.Perm α) (h0 : g ∘ σ0 = f) :
    Nat.card {σ : Equiv.Perm α // g ∘ σ = f} = Nat.card {τ : Equiv.Perm α // g ∘ τ = g} := by
  refine Nat.card_congr
    { toFun := fun σ => ⟨σ.1 * σ0⁻¹, ?_⟩
      invFun := fun τ => ⟨τ.1 * σ0, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · funext a
    have h1 := congrFun σ.2 (σ0⁻¹ a)
    have h2 := congrFun h0 (σ0⁻¹ a)
    simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.apply_symm_apply,
      Equiv.Perm.inv_def] at h1 h2 ⊢
    rw [h1, ← h2]
  · funext a
    have h1 := congrFun τ.2 (σ0 a)
    have h2 := congrFun h0 a
    simp only [Function.comp_apply, Equiv.Perm.mul_apply] at h1 h2 ⊢
    rw [h1]; exact h2
  · intro σ; ext a; simp
  · intro τ; ext a; simp

section phi
variable {k : ℕ} {d : Fin k → ℕ}

noncomputable def phi (G : Graph d) (r v : Vertex d) : Fin (k + 1) := ⟨min (G.dist r v) k, by omega⟩

theorem dist_le_k {G : Graph d} (hG : G.Connected) (hk : G.diam = k) (r v : Vertex d) :
    G.dist r v ≤ k := by
  have h := SimpleGraph.dist_le_diam (G := G) (SimpleGraph.connected_iff_ediam_ne_top.mp hG)
    (u := r) (v := v)
  omega

theorem phi_val {G : Graph d} (hG : G.Connected) (hk : G.diam = k) (r v : Vertex d) :
    ((phi G r v : Fin (k + 1)) : ℕ) = G.dist r v := by
  have := dist_le_k hG hk r v
  simp only [phi]
  omega

theorem phi_card {G : Graph d} (hG : G.Connected) (hk : G.diam = k) {r : Vertex d}
    (hr : profile d G r) (i : Fin (k + 1)) :
    Nat.card {v // phi G r v = i} = Nat.card {v // lev d v = i} := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [card_lev_zero, Nat.card_eq_one_iff_unique]
    have key : ∀ v, phi G r v = 0 ↔ v = r := by
      intro v
      rw [Fin.ext_iff, phi_val hG hk]
      simp only [Fin.val_zero]
      rw [hG.dist_eq_zero_iff]
      exact eq_comm
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨r, (key r).mpr rfl⟩⟩⟩
    rw [(key _).mp a.2, (key _).mp b.2]
  · rw [card_lev_succ]
    have := hr j
    rw [← Nat.card_coe_set_eq] at this
    rw [← this]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro v
    rw [Set.mem_ofPred_eq, Fin.ext_iff, phi_val hG hk]
    simp

theorem mem_fibre_iff (rooted trees : Bool) (cap : Option ℕ) (G : Graph d)
    (hGc : graphConditions trees cap G) (r : Vertex d) (hr : r ∈ Rset rooted G)
    (σ : Equiv.Perm (Vertex d)) :
    (σ ∈ Gam d rooted ∧ condX trees cap (σ • G) ∧ σ.symm (root d) = r) ↔
      lev d ∘ σ = phi G r := by
  have hconn : G.Connected := hGc.1
  have hk : G.diam = k := hGc.2.1
  constructor
  · rintro ⟨hΓ, ⟨hcond, hfix⟩, hσr⟩
    have hσr0 : σ r = root d := by rw [← hσr]; simp
    funext v
    apply Fin.ext
    rw [Function.comp_apply, lev_val, phi_val hconn hk]
    have h1 : (σ • G).dist (σ r) (σ v) = G.dist r v := iso_dist (isoAct σ G) r v
    rw [hσr0] at h1
    rw [← h1]
    exact (dist_of_fixedLayers (σ • G) hcond.1 hfix (σ v)).symm
  · intro hφ
    have hσr0 : σ r = root d := by
      have h1 := congrFun hφ r
      have h2 : phi G r r = 0 := by
        apply Fin.ext
        rw [phi_val hconn hk]
        simp
      rw [Function.comp_apply, h2] at h1
      exact (lev_eq_zero_iff _).mp h1
    have hΓ : σ ∈ Gam d rooted := by
      intro h
      have h' := hr.1 h
      rw [h'] at hσr0
      exact hσr0
    have hcond : graphConditions trees cap (σ • G) := (graphConditions_smul trees cap σ G).mpr hGc
    refine ⟨hΓ, ⟨hcond, ?_⟩, ?_⟩
    · apply fixedLayers_of_dist _ hcond.1
      intro w
      obtain ⟨v, rfl⟩ := σ.surjective w
      have h1 : (σ • G).dist (σ r) (σ v) = G.dist r v := iso_dist (isoAct σ G) r v
      rw [hσr0] at h1
      rw [h1, ← phi_val hconn hk, ← congrFun hφ v, Function.comp_apply, lev_val]
    · rw [Equiv.symm_apply_eq]
      exact hσr0.symm

end phi
end OMA.Aux_mo136648

open OMA.S_mo_136648

namespace OMA.Aux_mo136648
open scoped Classical

section count
variable {k : ℕ} {d : Fin k → ℕ}

theorem count_X (rooted trees : Bool) (cap : Option ℕ) (G : Graph d)
    (hG : condT rooted trees cap G) :
    (Finset.univ.filter fun σ : Equiv.Perm (Vertex d) =>
        σ ∈ Gam d rooted ∧ condX trees cap (σ • G)).card =
      (Rset rooted G).ncard * ∏ i, (d i).factorial := by
  have hfin : (Rset rooted G).Finite := Set.toFinite _
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun σ : Equiv.Perm (Vertex d) => σ.symm (root d)) (t := hfin.toFinset) ?_]
  · have key : ∀ r ∈ hfin.toFinset,
        ((Finset.univ.filter fun σ : Equiv.Perm (Vertex d) =>
          σ ∈ Gam d rooted ∧ condX trees cap (σ • G)).filter
            fun σ => σ.symm (root d) = r).card = ∏ i, (d i).factorial := by
      intro r hr
      rw [Set.Finite.mem_toFinset] at hr
      have hfib : ((Finset.univ.filter fun σ : Equiv.Perm (Vertex d) =>
          σ ∈ Gam d rooted ∧ condX trees cap (σ • G)).filter
            fun σ => σ.symm (root d) = r) =
          Finset.univ.filter (fun σ : Equiv.Perm (Vertex d) => lev d ∘ σ = phi G r) := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← mem_fibre_iff rooted trees cap G hG.1 r hr σ]
        tauto
      rw [hfib, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      obtain ⟨σ0, h0⟩ := exists_perm_fiber (phi G r) (lev d)
        (fun i => phi_card hG.1.1 hG.1.2.1 hr.2 i)
      rw [card_torsor (phi G r) (lev d) σ0 h0, card_H]
    rw [Finset.sum_congr rfl key, Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card _ hfin]
  · intro σ hσ
    have hσ' := Finset.mem_filter.mp hσ
    simp only [Finset.mem_univ, true_and] at hσ'
    obtain ⟨hΓ, hX⟩ := hσ'
    show σ.symm (root d) ∈ hfin.toFinset
    rw [Set.Finite.mem_toFinset]
    have hroot : root d ∈ Rset rooted (σ • G) :=
      ⟨fun _ => rfl, profile_root_of_fixedLayers _ hX.1.1 hX.2⟩
    exact (mem_Rset_smul rooted hΓ G (σ.symm (root d))).mp (by simpa using hroot)

theorem card_image_eq_sum {α β : Type*} [DecidableEq β] (s : Finset α) (c : α → β) :
    ((s.image c).card : ℚ) = ∑ a ∈ s, 1 / ((s.filter fun a' => c a' = c a).card : ℚ) := by
  rw [Finset.sum_comp (fun b => 1 / ((s.filter fun a' => c a' = b).card : ℚ)) c]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have hpos : 0 < (s.filter fun a' => c a' = b).card := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  have : ((s.filter fun a' => c a' = b).card : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  simp [this]

end count
end OMA.Aux_mo136648

open OMA.S_mo_136648

namespace OMA.Aux_mo136648
open scoped Classical

section final
variable {k : ℕ} {d : Fin k → ℕ}

noncomputable def hw (rooted : Bool) (G : Graph d) : ℚ :=
  (automorphisms d rooted G : ℚ) / ((Rset rooted G).ncard : ℚ)

theorem hw_smul (rooted : Bool) {σ : Equiv.Perm (Vertex d)} (hσ : σ ∈ Gam d rooted)
    (G : Graph d) : hw rooted (σ • G) = hw rooted G := by
  unfold hw
  rw [aut_smul rooted hσ, ncard_Rset_smul rooted hσ]

theorem condX_condT (rooted trees : Bool) (cap : Option ℕ) (G : Graph d)
    (h : condX trees cap G) : condT rooted trees cap G :=
  ⟨h.1, ⟨root d, fun _ => rfl, profile_root_of_fixedLayers G h.1.1 h.2⟩⟩

theorem card_Gam (rooted : Bool) :
    (Finset.univ.filter fun σ : Equiv.Perm (Vertex d) => σ ∈ Gam d rooted).card =
      Nat.card (Gam d rooted) := by
  rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]

theorem double_count (rooted trees : Bool) (cap : Option ℕ) :
    (∑ G : Graph d, if condT rooted trees cap G then hw rooted G *
      ((Finset.univ.filter fun σ : Equiv.Perm (Vertex d) =>
        σ ∈ Gam d rooted ∧ condX trees cap (σ • G)).card : ℚ) else 0) =
    (Nat.card (Gam d rooted) : ℚ) *
      ∑ G : Graph d, if condX trees cap G then hw rooted G else 0 := by
  have h2 : ∀ G : Graph d, (if condT rooted trees cap G then hw rooted G *
      ((Finset.univ.filter fun σ : Equiv.Perm (Vertex d) =>
        σ ∈ Gam d rooted ∧ condX trees cap (σ • G)).card : ℚ) else 0) =
      ∑ σ : Equiv.Perm (Vertex d),
        if σ ∈ Gam d rooted ∧ condX trees cap (σ • G) then hw rooted G else 0 := by
    intro G
    by_cases hT : condT rooted trees cap G
    · rw [if_pos hT, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · rw [if_neg hT]
      symm
      apply Finset.sum_eq_zero
      intro σ _
      rw [if_neg]
      rintro ⟨hσ, hX⟩
      exact hT ((condT_smul rooted trees cap hσ G).mp (condX_condT rooted trees cap _ hX))
  simp_rw [h2]
  rw [Finset.sum_comm]
  have h3 : ∀ σ : Equiv.Perm (Vertex d),
      (∑ G : Graph d, if σ ∈ Gam d rooted ∧ condX trees cap (σ • G) then hw rooted G else 0) =
      if σ ∈ Gam d rooted then
        ∑ G : Graph d, if condX trees cap G then hw rooted G else 0 else 0 := by
    intro σ
    by_cases hσ : σ ∈ Gam d rooted
    · rw [if_pos hσ]
      simp only [hσ, true_and]
      have := Equiv.sum_comp (MulAction.toPerm σ : Equiv.Perm (Graph d))
        (fun G' : Graph d => if condX trees cap G' then hw rooted G' else 0)
      rw [← this]
      apply Finset.sum_congr rfl
      intro G _
      show _ = if condX trees cap (σ • G) then hw rooted (σ • G) else 0
      rw [hw_smul rooted hσ]
    · rw [if_neg hσ]
      apply Finset.sum_eq_zero
      intro G _
      rw [if_neg]
      exact fun h => hσ h.1
  simp_rw [h3]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_Gam]

theorem fibre_card_orbit (rooted trees : Bool) (cap : Option ℕ) (G : Graph d)
    (hG : condT rooted trees cap G) :
    ((Finset.univ.filter (condT rooted trees cap)).filter
      fun G' => isoClass d rooted G' = isoClass d rooted G).card =
      (MulAction.orbit (Gam d rooted) G).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext G'
  simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
    isoClass_eq_orbit]
  constructor
  · rintro ⟨_, h⟩
    rw [← h]
    exact MulAction.mem_orbit_self G'
  · intro h
    refine ⟨?_, MulAction.orbit_eq_iff.mpr h⟩
    obtain ⟨γ, rfl⟩ := h
    exact (condT_smul rooted trees cap γ.2 G).mpr hG

theorem classCount_eq (rooted trees : Bool) (cap : Option ℕ) :
    ((classCount d rooted trees cap : ℕ) : ℚ) * (Nat.card (Gam d rooted) : ℚ) =
      ∑ G : Graph d, if condT rooted trees cap G then (automorphisms d rooted G : ℚ) else 0 := by
  have hfin : Finite (Graph d) :=
    Finite.of_injective (fun G : Graph d => G.Adj) (fun _ _ h => SimpleGraph.ext h)
  have hS : {G : Graph d | graphConditions trees cap G ∧
      ∃ r : Vertex d, (rooted = true → r = root d) ∧ profile d G r} =
      ((Finset.univ.filter (condT rooted trees cap) : Finset (Graph d)) : Set (Graph d)) := by
    ext G
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
    rfl
  have h1 : classCount d rooted trees cap =
      ((Finset.univ.filter (condT rooted trees cap)).image (isoClass d rooted)).card := by
    unfold classCount
    rw [hS, ← Finset.coe_image, Set.ncard_coe_finset]
  rw [h1, card_image_eq_sum, Finset.sum_mul, ← Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro G hG
  have hGc : condT rooted trees cap G := (Finset.mem_filter.mp hG).2
  rw [fibre_card_orbit rooted trees cap G hGc, aut_eq]
  have h2 := orb_stab (H := Gam d rooted) G
  have hpos : 0 < Nat.card (MulAction.orbit (Gam d rooted) G) := by
    have : Nonempty (MulAction.orbit (Gam d rooted) G) := ⟨⟨G, MulAction.mem_orbit_self G⟩⟩
    exact Nat.card_pos
  rw [Nat.card_coe_set_eq] at hpos
  rw [← Nat.card_coe_set_eq] at hpos ⊢
  rw [← h2]
  push_cast
  field_simp

end final
end OMA.Aux_mo136648

open OMA.S_mo_136648

namespace OMA.Aux_mo136648
open scoped Classical

section keysec
variable {k : ℕ} {d : Fin k → ℕ}

theorem rset_ncard (rooted trees : Bool) (cap : Option ℕ) (G : Graph d)
    (hX : condX trees cap G) :
    ((Rset rooted G).ncard : ℚ) =
      if rooted = true then 1 else ({v : Vertex d | profile d G v}.ncard : ℚ) := by
  cases rooted
  · have : Rset false G = {v | profile d G v} := by
      ext r
      simp [Rset]
    simp [this]
  · have : Rset true G = {root d} := by
      ext r
      simp only [Rset, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · exact fun h => h.1 trivial
      · rintro rfl
        exact ⟨fun _ => rfl, profile_root_of_fixedLayers G hX.1.1 hX.2⟩
    simp [this]

theorem key (rooted trees : Bool) (cap : Option ℕ) :
    (classCount d rooted trees cap : ℚ) = labeledSum d rooted trees cap := by
  have hN := classCount_eq (d := d) rooted trees cap
  have hDC := double_count (d := d) rooted trees cap
  have hLHS : (∑ G : Graph d, if condT rooted trees cap G then hw rooted G *
      ((Finset.univ.filter fun σ : Equiv.Perm (Vertex d) =>
        σ ∈ Gam d rooted ∧ condX trees cap (σ • G)).card : ℚ) else 0) =
      (∏ i, ((d i).factorial : ℚ)) *
        ∑ G : Graph d, if condT rooted trees cap G then (automorphisms d rooted G : ℚ) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro G _
    by_cases hT : condT rooted trees cap G
    · rw [if_pos hT, if_pos hT, count_X rooted trees cap G hT]
      have hpos : 0 < (Rset rooted G).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hT.2
      have hne : ((Rset rooted G).ncard : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
      unfold hw
      push_cast
      field_simp
    · simp [hT]
  have hSB : (∑ G : Graph d, if condX trees cap G then hw rooted G else 0) =
      ∑ G : Graph d, if graphConditions trees cap G ∧ fixedLayers d G then
        (automorphisms d rooted G : ℚ) /
          (if rooted = true then 1 else ({v : Vertex d | profile d G v}.ncard : ℚ)) else 0 := by
    apply Finset.sum_congr rfl
    intro G _
    by_cases hX : condX trees cap G
    · have hX' : graphConditions trees cap G ∧ fixedLayers d G := hX
      rw [if_pos hX, if_pos hX']
      unfold hw
      rw [rset_ncard rooted trees cap G hX]
    · have hX' : ¬ (graphConditions trees cap G ∧ fixedLayers d G) := hX
      rw [if_neg hX, if_neg hX']
  have hfin : Finite (Graph d) :=
    Finite.of_injective (fun G : Graph d => G.Adj) (fun _ _ h => SimpleGraph.ext h)
  have hΓ : (Nat.card (Gam d rooted) : ℚ) ≠ 0 := by
    have : Nonempty (Gam d rooted) := ⟨⟨1, one_mem _⟩⟩
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hH : (∏ i, ((d i).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by positivity
  rw [hLHS] at hDC
  have hmain : (classCount d rooted trees cap : ℚ) * (∏ i, ((d i).factorial : ℚ)) =
      ∑ G : Graph d, if condX trees cap G then hw rooted G else 0 := by
    apply mul_left_cancel₀ hΓ
    calc (Nat.card (Gam d rooted) : ℚ) * ((classCount d rooted trees cap : ℚ) *
            (∏ i, ((d i).factorial : ℚ)))
        = (∏ i, ((d i).factorial : ℚ)) *
            ((classCount d rooted trees cap : ℚ) * (Nat.card (Gam d rooted) : ℚ)) := by ring
      _ = _ := by rw [hN]; exact hDC
  rw [hSB] at hmain
  unfold labeledSum
  rw [eq_div_iff hH]
  exact hmain

end keysec

theorem main_proof : ∀ (k : ℕ) (d : Fin k → ℕ) (c : ℕ),
    (classCount d true true none : ℚ) = labeledSum d true true none ∧
    (classCount d true true (some c) : ℚ) = labeledSum d true true (some c) ∧
    (classCount d false false none : ℚ) = labeledSum d false false none :=
  fun _ _ _ => ⟨key _ _ _, key _ _ _, key _ _ _⟩

end OMA.Aux_mo136648

theorem OMA.solution : type_of% @OMA.S_mo_136648.main :=
  OMA.Aux_mo136648.main_proof

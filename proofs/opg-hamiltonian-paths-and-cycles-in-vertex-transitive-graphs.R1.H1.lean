import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1

open OMA.S_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs

namespace OMA_Turner_OPG

private lemma exists_adj_of_walk {V : Type} {G : SimpleGraph V} :
    ∀ {x y : V}, G.Walk x y → x ≠ y → ∃ z, G.Adj x z
  | _, _, .nil, h => absurd rfl h
  | _, _, .cons hadj _, _ => ⟨_, hadj⟩

private def autSubgroup {V : Type} (G : SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {σ | ∀ a b : V, G.Adj (σ a) (σ b) ↔ G.Adj a b}
  mul_mem' := fun h1 h2 a b => (h1 _ _).trans (h2 a b)
  one_mem' := fun _ _ => Iff.rfl
  inv_mem' := fun {σ} h a b => by
    have h1 := h (σ⁻¹ a) (σ⁻¹ b)
    simpa using h1.symm

private lemma orbit_inj_of_prime_order {V : Type} {G : SimpleGraph V} (p : ℕ) (hp : p.Prime)
    (σ : autSubgroup G) (hord : orderOf σ = p) (v₀ : V) (hmove : σ.1 v₀ ≠ v₀) :
    Function.Injective (fun k : Fin p => (σ ^ (k : ℕ)).1 v₀) := by
  have hpow_p : σ ^ p = 1 := hord ▸ pow_orderOf_eq_one σ
  have hfix_mul : ∀ d m : ℕ, (σ ^ d).1 v₀ = v₀ → (σ ^ (d * m)).1 v₀ = v₀ := by
    intro d m hd
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, pow_add]
      change ((σ ^ (d * m)).1 ((σ ^ d).1 v₀)) = v₀
      rw [hd, ih]
  intro i j hij
  by_contra hne
  have hne_val : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
  have hd_fix : ∀ a b : ℕ, a < b → b < p → (σ ^ a).1 v₀ = (σ ^ b).1 v₀ → False := by
    intro a b hab hbp heq
    set d : ℕ := b - a
    have hd_pos : 0 < d := by omega
    have hd_lt : d < p := by omega
    have hba : a + d = b := by omega
    have hd_v0 : (σ ^ d).1 v₀ = v₀ := by
      rw [← hba, pow_add] at heq
      have h1 : (σ ^ a).1 v₀ = (σ ^ a).1 ((σ ^ d).1 v₀) := heq
      exact ((σ ^ a).1.injective h1).symm
    have hcop : Nat.Coprime d p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)).symm
    haveI : Fact p.Prime := ⟨hp⟩
    have hd_z_ne : (d : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp h0
      exact Nat.not_dvd_of_pos_of_lt hd_pos hd_lt hdvd
    set m : ℕ := ((d : ZMod p)⁻¹).val
    have hmod1 : (d * m) % p = 1 := by
      have hz : ((d * m : ℕ) : ZMod p) = 1 := by
        push_cast
        have hm_cast : (m : ZMod p) = (d : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
        rw [hm_cast, mul_inv_cancel₀ hd_z_ne]
      have h1 := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_one] at h1
      exact h1
    have hdm : d * m = p * (d * m / p) + 1 := by
      have := Nat.div_add_mod (d * m) p
      omega
    have hfix1 := hfix_mul d m hd_v0
    rw [hdm, pow_add, pow_mul, hpow_p, one_pow, one_mul, pow_one] at hfix1
    exact hmove hfix1
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · exact hd_fix i.1 j.1 hlt j.2 hij
  · exact hd_fix j.1 i.1 hgt i.2 hij.symm

private def cycleWalk {V : Type} {G : SimpleGraph V} (τ : autSubgroup G) (v₀ : V)
    (hadj : G.Adj v₀ (τ.1 v₀)) :
    ∀ (start len : ℕ), G.Walk ((τ ^ start).1 v₀) ((τ ^ (start + len)).1 v₀)
  | start, 0 => SimpleGraph.Walk.nil
  | start, len + 1 =>
    have hstep : G.Adj ((τ ^ start).1 v₀) ((τ ^ (start + 1)).1 v₀) := by
      have h1 := (τ ^ start).2 v₀ (τ.1 v₀)
      have h2 : (τ ^ start).1 (τ.1 v₀) = (τ ^ (start + 1)).1 v₀ := by
        rw [pow_succ]; rfl
      rw [← h2]
      exact h1.mpr hadj
    have heq : start + 1 + len = start + (len + 1) := by omega
    SimpleGraph.Walk.cons hstep ((cycleWalk τ v₀ hadj (start + 1) len).copy rfl (by rw [heq]))

private lemma cycleWalk_support {V : Type} {G : SimpleGraph V} (τ : autSubgroup G) (v₀ : V)
    (hadj : G.Adj v₀ (τ.1 v₀)) :
    ∀ (start len : ℕ),
      (cycleWalk τ v₀ hadj start len).support =
      (List.range (len + 1)).map (fun i => (τ ^ (start + i)).1 v₀)
  | start, 0 => by simp [cycleWalk]
  | start, len + 1 => by
    simp only [cycleWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy,
      cycleWalk_support τ v₀ hadj (start + 1) len]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [add_zero]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]
    have hidx : start + 1 + i = start + (i + 1) := by omega
    rw [hidx]

end OMA_Turner_OPG

theorem OMA.solution : OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1.H1 := by
  classical
  open OMA_Turner_OPG in
  intro V _ _ G hcard3 hprime hconn hvt
  set p : ℕ := Fintype.card V
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hdvd : p ∣ Fintype.card (autSubgroup G) := by
    let stab : Finset (autSubgroup G) := Finset.univ.filter (fun σ => σ.1 v₀ = v₀)
    have hfib : Fintype.card (autSubgroup G) =
        ∑ w : V, (Finset.univ.filter (fun σ : autSubgroup G => σ.1 v₀ = w)).card := by
      have h := Finset.card_eq_sum_card_fiberwise (f := fun σ : autSubgroup G => σ.1 v₀)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      simpa using h
    have hconst : ∀ w : V,
        (Finset.univ.filter (fun σ : autSubgroup G => σ.1 v₀ = w)).card = stab.card := by
      intro w
      obtain ⟨fw, hfw⟩ := hvt v₀ w
      let ew : autSubgroup G := ⟨fw.toEquiv, fun a b => fw.map_rel_iff⟩
      have hew : ew.1 v₀ = w := hfw
      refine Finset.card_bij (fun σ _ => ew⁻¹ * σ) ?_ ?_ ?_
      · intro σ hσ
        have hσw : σ.1 v₀ = w := (Finset.mem_filter.mp hσ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change ew.1⁻¹ (σ.1 v₀) = v₀
        simp [hσw, ← hew]
      · intro σ₁ _ σ₂ _ heq
        exact mul_left_cancel heq
      · intro τ hτ
        have hτ0 : τ.1 v₀ = v₀ := (Finset.mem_filter.mp hτ).2
        refine ⟨ew * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_mul_cancel_left ew τ⟩
        change ew.1 (τ.1 v₀) = w
        rw [hτ0, hew]
    rw [hfib]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact dvd_mul_right p stab.card
  haveI : Fact p.Prime := ⟨hprime⟩
  obtain ⟨σ, hσ_ord⟩ := exists_prime_orderOf_dvd_card p hdvd
  have hσ_ne1 : σ ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hσ_ord
    omega
  have hex_move : ∃ x : V, σ.1 x ≠ x := by
    by_contra hall
    push_neg at hall
    apply hσ_ne1
    ext x
    exact hall x
  obtain ⟨x₀, hx₀⟩ := hex_move
  have hσ_inj := orbit_inj_of_prime_order p hprime σ hσ_ord x₀ hx₀
  have hσ_bij : Function.Bijective (fun k : Fin p => (σ ^ (k : ℕ)).1 x₀) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hσ_inj, by simp [p]⟩
  have hother : ∃ y : V, y ≠ x₀ := ⟨σ.1 x₀, hx₀⟩
  obtain ⟨y, hy⟩ := hother
  obtain ⟨w_xy⟩ := hconn.preconnected x₀ y
  obtain ⟨u, hu_adj⟩ := exists_adj_of_walk w_xy (Ne.symm hy)
  obtain ⟨d, hd_eq⟩ := hσ_bij.2 u
  dsimp only at hd_eq
  have hd_pos : 0 < d.1 := by
    by_contra h0
    have hd0 : d.1 = 0 := by omega
    rw [hd0, pow_zero] at hd_eq
    exact hu_adj.ne hd_eq
  let τ : autSubgroup G := σ ^ d.1
  have hτ_adj : G.Adj x₀ (τ.1 x₀) := by
    change G.Adj x₀ ((σ ^ d.1).1 x₀)
    rw [hd_eq]
    exact hu_adj
  have hτ_move : τ.1 x₀ ≠ x₀ := hτ_adj.ne.symm
  have hτ_ne1 : τ ≠ 1 := fun h1 => hτ_move (by rw [h1]; rfl)
  have hτ_ord : orderOf τ = p := by
    have hdvd_p : orderOf τ ∣ p := by
      refine orderOf_dvd_of_pow_eq_one ?_
      dsimp only [τ]
      have hσp : σ ^ p = 1 := hσ_ord ▸ pow_orderOf_eq_one σ
      rw [← pow_mul, mul_comm, pow_mul, hσp, one_pow]
    rcases hprime.eq_one_or_self_of_dvd _ hdvd_p with h1 | hp_eq
    · exact absurd (orderOf_eq_one_iff.mp h1) hτ_ne1
    · exact hp_eq
  have hτ_inj := orbit_inj_of_prime_order p hprime τ hτ_ord x₀ hτ_move
  have hτ_bij : Function.Bijective (fun k : Fin p => (τ ^ (k : ℕ)).1 x₀) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hτ_inj, by simp [p]⟩
  let walk := cycleWalk τ x₀ hτ_adj 0 (p - 1)
  refine ⟨(τ ^ 0).1 x₀, (τ ^ (0 + (p - 1))).1 x₀, walk, ?_⟩
  intro v
  have hsupp : walk.support = (List.range p).map (fun i => (τ ^ i).1 x₀) := by
    have h := cycleWalk_support τ x₀ hτ_adj 0 (p - 1)
    have hp1 : p - 1 + 1 = p := by omega
    simpa [walk, hp1] using h
  rw [hsupp]
  have hnodup : ((List.range p).map (fun i => (τ ^ i).1 x₀)).Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq
    have ha' : a < p := List.mem_range.mp ha
    have hb' : b < p := List.mem_range.mp hb
    exact congrArg Fin.val (@hτ_inj ⟨a, ha'⟩ ⟨b, hb'⟩ heq)
  have hmem : v ∈ (List.range p).map (fun i => (τ ^ i).1 x₀) := by
    obtain ⟨k, rfl⟩ := hτ_bij.2 v
    exact List.mem_map.mpr ⟨k.1, List.mem_range.mpr k.2, rfl⟩
  rw [List.Nodup.count hnodup, if_pos hmem]

import OMAStatements.S_mo_476736

open OMA.S_mo_476736 Finset

theorem OMA.solution : type_of% @OMA.S_mo_476736.main := by
  classical
  intro n p hp _
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let K := ZMod p
  let V := Fin n → K
  let P := Projectivization K V
  letI : Fintype P := Fintype.ofFinite _
  have hvcard : Nat.card V = p ^ n := by
    change Nat.card (Fin n → ZMod p) = p ^ n
    rw [← @Fintype.card_eq_nat_card (Fin n → ZMod p) inferInstance]
    simp only [Fintype.card_pi_const, ZMod.card]
  have hkcard : Nat.card K = p := Nat.card_zmod p
  have hP : Fintype.card P = (p ^ n - 1) / (p - 1) := by
    rw [Fintype.card_eq_nat_card, Projectivization.card'' K V, hvcard, hkcard]
  have hdim : Module.finrank K V = n := by simp [V]
  constructor
  · rw [← hP]
    let S : Finset V := univ.image (fun L : P => L.rep)
    have hinj : Function.Injective (fun L : P => L.rep) := by
      intro L L' h
      change L.rep = L'.rep at h
      apply Projectivization.submodule_injective
      rw [L.submodule_eq, L'.submodule_eq, h]
    have hcard : S.card = Fintype.card P := by
      dsimp only [S]
      rw [card_image_of_injective _ hinj, card_univ]
    have hS : KSpanning n p 1 S := by
      intro W hW
      let L : P := Projectivization.mk'' W hW
      refine ⟨fun _ => L.rep, fun _ => mem_image.2 ⟨L, mem_univ _, rfl⟩, ?_⟩
      rw [Set.range_const, ← L.submodule_eq]
      exact Projectivization.submodule_mk'' W hW
    have hmem : ∃ S, KSpanning n p 1 S ∧ S.card = Fintype.card P := ⟨S, hS, hcard⟩
    refine le_antisymm (Nat.sInf_le (by exact hmem)) ?_
    obtain ⟨S', hS', hcard'⟩ := Nat.sInf_mem (Set.nonempty_of_mem
      (show Fintype.card P ∈ {c : ℕ | ∃ S, KSpanning n p 1 S ∧ S.card = c} from hmem))
    change S'.card = C n p 1 at hcard'
    rw [← hcard']
    have hex (L : P) : ∃ x ∈ S', Submodule.span K {x} = L.submodule := by
      obtain ⟨v, hv, hspan⟩ := hS' L.submodule L.finrank_submodule
      have he : Set.range v = {v 0} := by
        ext x
        simp [Subsingleton.elim (α := Fin 1) _ 0, eq_comm]
      exact ⟨v 0, hv 0, he ▸ hspan⟩
    choose x hx hspan using hex
    exact card_le_card_of_injOn (fun L => x L) (fun L _ => hx L) (by
      intro L _ L' _ he
      change x L = x L' at he
      apply Projectivization.submodule_injective
      rw [← hspan L, ← hspan L', he])
  · let b := Pi.basisFun K (Fin n)
    let S : Finset V := univ.image b
    have hcard : S.card = n := by
      dsimp only [S]
      rw [card_image_of_injective _ b.injective, card_univ, Fintype.card_fin]
    have hS : KSpanning n p n S := by
      intro W hW
      have ht : W = ⊤ := Submodule.eq_top_of_finrank_eq (hW.trans hdim.symm)
      exact ⟨b, fun i => mem_image.2 ⟨i, mem_univ _, rfl⟩, ht.symm ▸ b.span_eq⟩
    have hmem : n ∈ {c : ℕ | ∃ S, KSpanning n p n S ∧ S.card = c} := ⟨S, hS, hcard⟩
    refine le_antisymm (Nat.sInf_le hmem) ?_
    obtain ⟨S', hS', hcard'⟩ := Nat.sInf_mem (Set.nonempty_of_mem hmem)
    obtain ⟨v, hv, hspan⟩ := hS' ⊤ (by simpa only [finrank_top] using hdim)
    have hle : (univ.image v).card ≤ S'.card := card_le_card (by
      rintro _ hx
      obtain ⟨i, _, rfl⟩ := mem_image.1 hx
      exact hv i)
    have hle' : n ≤ (univ.image v).card := by
      have h := finrank_span_le_card (R := K) (Set.range v)
      rwa [hspan, finrank_top, hdim, Set.toFinset_range] at h
    change S'.card = C n p n at hcard'
    exact hcard' ▸ hle'.trans hle

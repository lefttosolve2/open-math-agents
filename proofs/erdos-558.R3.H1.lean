import OMAReductions.R_erdos_558_R3

section
open Classical

private lemma forces_c4_upper (k : ℕ) (hk : 1 ≤ k) :
    OMA.S_erdos_558.Forces k 2 2 (k ^ 2 + k + 2) := by
  set N := k ^ 2 + k + 2 with hN_def
  intro c
  let distPairs : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  let common (i : Fin k) (p : Fin N × Fin N) : Finset (Fin N) :=
    ((Finset.univ.erase p.1).erase p.2).filter (fun v => c s(v, p.1) = i ∧ c s(v, p.2) = i)
  by_cases hex : ∃ i : Fin k, ∃ p ∈ distPairs, 2 ≤ (common i p).card
  · obtain ⟨i, ⟨u1, u2⟩, hp, hcard⟩ := hex
    have hu12 : u1 ≠ u2 := (Finset.mem_filter.mp hp).2
    obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < (common i (u1, u2)).card)
    have hv1' := Finset.mem_filter.mp hv1
    have hv2' := Finset.mem_filter.mp hv2
    have hv1_ne_u2 : v1 ≠ u2 := (Finset.mem_erase.mp hv1'.1).1
    have hv1_ne_u1 : v1 ≠ u1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv1'.1).2).1
    have hv2_ne_u2 : v2 ≠ u2 := (Finset.mem_erase.mp hv2'.1).1
    have hv2_ne_u1 : v2 ≠ u1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv2'.1).2).1
    refine ⟨i, {u1, u2}, {v1, v2}, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxS hxT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxS hxT
      rcases hxS with rfl | rfl <;> rcases hxT with h | h
      · exact hv1_ne_u1 h.symm
      · exact hv2_ne_u1 h.symm
      · exact hv1_ne_u2 h.symm
      · exact hv2_ne_u2 h.symm
    · rw [Finset.card_pair hu12]
    · rw [Finset.card_pair hv12]
    · intro u hu v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · simpa [Sym2.eq_swap] using hv1'.2.1
      · simpa [Sym2.eq_swap] using hv2'.2.1
      · simpa [Sym2.eq_swap] using hv1'.2.2
      · simpa [Sym2.eq_swap] using hv2'.2.2
  · exfalso
    push_neg at hex
    have hupper : ∑ i : Fin k, ∑ p ∈ distPairs, (common i p).card ≤ k * distPairs.card := by
      calc ∑ i : Fin k, ∑ p ∈ distPairs, (common i p).card
          ≤ ∑ _i : Fin k, ∑ _p ∈ distPairs, 1 := by
            refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun p hp => ?_))
            have := hex i p hp; omega
        _ = k * distPairs.card := by simp
    have hdist_card : distPairs.card = N * (N - 1) := by
      have hdiag : Finset.univ.filter (fun p : Fin N × Fin N => p.1 = p.2) =
          Finset.univ.image (fun x : Fin N => (x, x)) := by
        ext ⟨x, y⟩; simp [eq_comm]
      have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N × Fin N)))
        (p := fun p => p.1 = p.2)
      rw [hdiag, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
        Finset.card_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsplit
      have hd_eq : distPairs = Finset.univ.filter (fun p : Fin N × Fin N => ¬ p.1 = p.2) := rfl
      rw [← hd_eq] at hsplit
      have hNN : N * N = N * (N - 1) + N := by
        have h1 : 1 ≤ N := by omega
        calc N * N = N * ((N - 1) + 1) := by rw [Nat.sub_add_cancel h1]
          _ = N * (N - 1) + N := by ring
      omega
    let nbr (i : Fin k) (v : Fin N) : Finset (Fin N) :=
      (Finset.univ.erase v).filter (fun u => c s(v, u) = i)
    have hswap : ∀ i : Fin k, ∑ p ∈ distPairs, (common i p).card =
        ∑ v : Fin N, (nbr i v).card * ((nbr i v).card - 1) := by
      intro i
      have h1 : ∑ p ∈ distPairs, (common i p).card =
          ∑ p ∈ distPairs, ∑ v : Fin N, if v ∈ common i p then 1 else 0 := by
        apply Finset.sum_congr rfl; intro p _; simp
      rw [h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      have hfilt : distPairs.filter (fun p => v ∈ common i p) =
          ((nbr i v) ×ˢ (nbr i v)).filter (fun p => p.1 ≠ p.2) := by
        ext ⟨u1, u2⟩
        simp only [Finset.mem_filter, distPairs, common, nbr, Finset.mem_product,
          Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        constructor
        · rintro ⟨hu12, ⟨hv2, hv1⟩, hc1, hc2⟩
          exact ⟨⟨⟨hv1.symm, hc1⟩, ⟨hv2.symm, hc2⟩⟩, hu12⟩
        · rintro ⟨⟨⟨hu1v, hc1⟩, ⟨hu2v, hc2⟩⟩, hu12⟩
          exact ⟨hu12, ⟨hu2v.symm, hu1v.symm⟩, hc1, hc2⟩
      rw [← Finset.card_filter, hfilt]
      let S := nbr i v
      have hdiagS : (S ×ˢ S).filter (fun p => p.1 = p.2) = S.image (fun x => (x, x)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
        · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨⟨ha, ha⟩, rfl⟩
      have hsp := Finset.card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p => p.1 = p.2)
      rw [hdiagS, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
        Finset.card_product] at hsp
      have hSS : S.card * S.card = S.card * (S.card - 1) + S.card := by
        cases hc : S.card with
        | zero => simp
        | succ m => simp [Nat.mul_succ]
      change ((S ×ˢ S).filter (fun p => ¬ p.1 = p.2)).card = S.card * (S.card - 1)
      omega
    have hdeg_sum : ∀ v : Fin N, ∑ i : Fin k, (nbr i v).card = N - 1 := by
      intro v
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)) : Set (Fin k))
          (fun i => nbr i v) := by
        intro i1 _ i2 _ hne
        change Disjoint (nbr i1 v) (nbr i2 v)
        rw [Finset.disjoint_left]
        intro u h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hunion : Finset.univ.biUnion (fun i : Fin k => nbr i v) = Finset.univ.erase v := by
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, nbr, Finset.mem_filter,
          Finset.mem_erase]
        constructor
        · rintro ⟨_, hu, _⟩; exact hu
        · intro hu; exact ⟨c s(v, u), hu, rfl⟩
      rw [← Finset.card_biUnion hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]
    -- Cauchy-Schwarz in ℤ for each v
    have hcs : ∀ v : Fin N,
        ((N - 1 : ℤ) ^ 2) - (k : ℤ) * (N - 1 : ℤ) ≤
        (k : ℤ) * ∑ i : Fin k, ((nbr i v).card : ℤ) * (((nbr i v).card : ℤ) - 1) := by
      intro v
      have hnn : (0 : ℤ) ≤ ∑ i : Fin k, ∑ j : Fin k,
          (((nbr i v).card : ℤ) - ((nbr j v).card : ℤ)) ^ 2 :=
        Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
      have hexp : ∑ i : Fin k, ∑ j : Fin k,
          (((nbr i v).card : ℤ) - ((nbr j v).card : ℤ)) ^ 2 =
          2 * (k : ℤ) * (∑ i : Fin k, ((nbr i v).card : ℤ) ^ 2) -
          2 * (∑ i : Fin k, ((nbr i v).card : ℤ)) ^ 2 := by
        have h1 : ∀ i j : Fin k,
            (((nbr i v).card : ℤ) - ((nbr j v).card : ℤ)) ^ 2 =
            ((nbr i v).card : ℤ) ^ 2 - 2 * (((nbr i v).card : ℤ) * ((nbr j v).card : ℤ)) +
            ((nbr j v).card : ℤ) ^ 2 := fun i j => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      have hs : ∑ i : Fin k, ((nbr i v).card : ℤ) = (N - 1 : ℤ) := by
        have := hdeg_sum v
        have h1 : 1 ≤ N := by omega
        have hcast : ((∑ i : Fin k, (nbr i v).card : ℕ) : ℤ) = ((N - 1 : ℕ) : ℤ) := by
          exact_mod_cast this
        rw [Nat.cast_sum, Nat.cast_sub h1] at hcast
        simpa using hcast
      have hsq : (N - 1 : ℤ) ^ 2 ≤ (k : ℤ) * ∑ i : Fin k, ((nbr i v).card : ℤ) ^ 2 := by
        rw [hexp, hs] at hnn
        linarith
      have hlin : ∑ i : Fin k, ((nbr i v).card : ℤ) * (((nbr i v).card : ℤ) - 1) =
          (∑ i : Fin k, ((nbr i v).card : ℤ) ^ 2) - (N - 1 : ℤ) := by
        have h2 : ∀ i : Fin k, ((nbr i v).card : ℤ) * (((nbr i v).card : ℤ) - 1) =
            ((nbr i v).card : ℤ) ^ 2 - ((nbr i v).card : ℤ) := fun i => by ring
        simp_rw [h2, Finset.sum_sub_distrib, hs]
      rw [hlin, mul_sub]
      linarith
    have htotalZ : (k : ℤ) * (∑ v : Fin N, ∑ i : Fin k,
        ((nbr i v).card : ℤ) * (((nbr i v).card : ℤ) - 1)) ≤
        (k : ℤ) * ((k : ℤ) * ((N : ℤ) * ((N : ℤ) - 1))) := by
      have hnat_eq : ∑ i : Fin k, ∑ p ∈ distPairs, (common i p).card =
          ∑ v : Fin N, ∑ i : Fin k, (nbr i v).card * ((nbr i v).card - 1) := by
        rw [Finset.sum_congr rfl (fun i _ => hswap i), Finset.sum_comm]
      rw [hnat_eq, hdist_card] at hupper
      have hcast : ((∑ v : Fin N, ∑ i : Fin k, (nbr i v).card * ((nbr i v).card - 1) : ℕ) : ℤ) ≤
          ((k * (N * (N - 1)) : ℕ) : ℤ) := by exact_mod_cast hupper
      have h1 : 1 ≤ N := by omega
      have hterm : ∀ v : Fin N, ∀ i : Fin k,
          (((nbr i v).card * ((nbr i v).card - 1) : ℕ) : ℤ) =
          ((nbr i v).card : ℤ) * (((nbr i v).card : ℤ) - 1) := by
        intro v i
        cases hc : (nbr i v).card with
        | zero => simp
        | succ m => push_cast; ring
      simp only [Nat.cast_sum] at hcast
      simp_rw [hterm] at hcast
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one] at hcast
      exact mul_le_mul_of_nonneg_left hcast (Nat.cast_nonneg k)
    have hlowZ : (N : ℤ) * (((N - 1 : ℤ) ^ 2) - (k : ℤ) * (N - 1 : ℤ)) ≤
        (k : ℤ) * (∑ v : Fin N, ∑ i : Fin k,
        ((nbr i v).card : ℤ) * (((nbr i v).card : ℤ) - 1)) := by
      rw [Finset.mul_sum]
      calc (N : ℤ) * (((N - 1 : ℤ) ^ 2) - (k : ℤ) * (N - 1 : ℤ))
          = ∑ _v : Fin N, (((N - 1 : ℤ) ^ 2) - (k : ℤ) * (N - 1 : ℤ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ v : Fin N, (k : ℤ) * ∑ i : Fin k,
              ((nbr i v).card : ℤ) * (((nbr i v).card : ℤ) - 1) :=
            Finset.sum_le_sum (fun v _ => hcs v)
    have hcomb : (N : ℤ) * (((N - 1 : ℤ) ^ 2) - (k : ℤ) * (N - 1 : ℤ)) ≤
        (k : ℤ) * ((k : ℤ) * ((N : ℤ) * ((N : ℤ) - 1))) := hlowZ.trans htotalZ
    have hN_cast : (N : ℤ) = (k : ℤ) ^ 2 + (k : ℤ) + 2 := by
      rw [hN_def]; push_cast; ring
    rw [hN_cast] at hcomb
    nlinarith

private lemma forces_mono {k s t m1 m2 : ℕ} (hm : m1 ≤ m2)
    (h1 : OMA.S_erdos_558.Forces k s t m1) : OMA.S_erdos_558.Forces k s t m2 := by
  intro c
  let emb : Fin m1 ↪ Fin m2 := ⟨fun x => ⟨x.val, by omega⟩, fun a b h => Fin.ext (by
    have := congrArg Fin.val h; simpa using this)⟩
  let c1 : Sym2 (Fin m1) → Fin k := fun e => c (Sym2.map emb e)
  obtain ⟨i, S, T, hdisj, hS, hT, hcol⟩ := h1 c1
  have hdisj' : Disjoint (S.map emb) (T.map emb) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, hveq⟩ := Finset.mem_map.mp hy
    have huv : v = u := emb.injective hveq
    subst huv
    exact Finset.disjoint_left.mp hdisj hu hv
  refine ⟨i, S.map emb, T.map emb, hdisj', by simp [hS], by simp [hT], ?_⟩
  intro u hu v hv
  obtain ⟨u0, hu0, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨v0, hv0, rfl⟩ := Finset.mem_map.mp hv
  exact hcol u0 hu0 v0 hv0

private lemma not_forces_prime_sq {k p : ℕ} (hp : p.Prime) (hpk : p ≤ k) :
    ¬ OMA.S_erdos_558.Forces k 2 2 (p ^ 2) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let e : Fin (p ^ 2) ≃ ZMod p × ZMod p :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_prod, ZMod.card, sq])
  let colZ : Sym2 (Fin (p ^ 2)) → ZMod p :=
    Sym2.lift ⟨fun u v => (e u).2 + (e v).2 - (e u).1 * (e v).1, fun u v => by ring⟩
  let c : Sym2 (Fin (p ^ 2)) → Fin k :=
    fun s => ⟨(colZ s).val, lt_of_lt_of_le (ZMod.val_lt _) hpk⟩
  intro hF
  obtain ⟨i, S, T, _, hS, hT, hcol⟩ := hF c
  obtain ⟨u1, u2, hu12, rfl⟩ := Finset.card_eq_two.mp hS
  obtain ⟨v1, v2, hv12, rfl⟩ := Finset.card_eq_two.mp hT
  have h11 : colZ s(u1, v1) = colZ s(u1, v2) := by
    have ha := congrArg Fin.val (hcol u1 (by simp) v1 (by simp))
    have hb := congrArg Fin.val (hcol u1 (by simp) v2 (by simp))
    exact ZMod.val_injective p (ha.trans hb.symm)
  have h21 : colZ s(u2, v1) = colZ s(u2, v2) := by
    have ha := congrArg Fin.val (hcol u2 (by simp) v1 (by simp))
    have hb := congrArg Fin.val (hcol u2 (by simp) v2 (by simp))
    exact ZMod.val_injective p (ha.trans hb.symm)
  have h12 : colZ s(u1, v1) = colZ s(u2, v1) := by
    have ha := congrArg Fin.val (hcol u1 (by simp) v1 (by simp))
    have hb := congrArg Fin.val (hcol u2 (by simp) v1 (by simp))
    exact ZMod.val_injective p (ha.trans hb.symm)
  simp only [colZ, Sym2.lift_mk] at h11 h21 h12
  have hprod : ((e u1).1 - (e u2).1) * ((e v1).1 - (e v2).1) = 0 := by
    linear_combination -h11 + h21
  rcases mul_eq_zero.mp hprod with hx | ha
  · have hx' : (e u1).1 = (e u2).1 := sub_eq_zero.mp hx
    have hy' : (e u1).2 = (e u2).2 := by linear_combination h12 + (e v1).1 * hx
    exact hu12 (e.injective (Prod.ext hx' hy'))
  · have ha' : (e v1).1 = (e v2).1 := sub_eq_zero.mp ha
    have hb' : (e v1).2 = (e v2).2 := by linear_combination h11 + (e u1).1 * ha
    exact hv12 (e.injective (Prod.ext ha' hb'))

theorem OMA.solution : OMA.R_erdos_558_R3.H1 := by
  intro k
  by_cases hk : k = 0
  · subst hk
    constructor
    · have hF1 : OMA.S_erdos_558.Forces 0 2 2 1 := fun c => (c s(0, 0)).elim0
      have hle : OMA.S_erdos_558.R 0 2 2 ≤ 1 := Nat.sInf_le hF1
      omega
    · intro p hp hpk; have := hp.two_le; omega
  · have hk1 : 1 ≤ k := by omega
    have hF : OMA.S_erdos_558.Forces k 2 2 (k ^ 2 + k + 2) := forces_c4_upper k hk1
    constructor
    · exact Nat.sInf_le hF
    · intro p hp hpk
      have hmem : OMA.S_erdos_558.Forces k 2 2 (OMA.S_erdos_558.R k 2 2) := by
        change OMA.S_erdos_558.R k 2 2 ∈ {N : ℕ | OMA.S_erdos_558.Forces k 2 2 N}
        exact Nat.sInf_mem (s := {N : ℕ | OMA.S_erdos_558.Forces k 2 2 N}) ⟨k ^ 2 + k + 2, hF⟩
      by_contra hle
      push Not at hle
      exact not_forces_prime_sq hp hpk (forces_mono hle hmem)

end

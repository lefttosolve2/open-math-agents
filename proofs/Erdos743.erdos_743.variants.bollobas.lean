import FormalConjectures.ErdosProblems.«743»

namespace OMA.E743
open Erdos743 SimpleGraph Sym2 Finset
open scoped Classical

noncomputable def opair (n : ℕ) (W : Set (Sym2 (Fin n))) (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  S.offDiag.filter fun p => s(p.1, p.2) ∉ W

noncomputable def wnbr (n : ℕ) (W : Set (Sym2 (Fin n))) (S : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  S.filter fun w => v ≠ w ∧ s(v, w) ∉ W

lemma opair_erase (n : ℕ) (W : Set (Sym2 (Fin n))) {S : Finset (Fin n)} {v : Fin n} (hv : v ∈ S) :
    (opair n W S).card = (opair n W (S.erase v)).card + 2 * (wnbr n W (S.erase v) v).card := by
  have hvE : v ∉ S.erase v := notMem_erase v S
  let A := opair n W (S.erase v)
  let B := ({v} ×ˢ S.erase v).filter fun p => s(p.1, p.2) ∉ W
  let C := (S.erase v ×ˢ {v}).filter fun p => s(p.1, p.2) ∉ W
  have hsp : opair n W S = A ∪ (B ∪ C) := by
    simp only [opair, A, B, C, show S.offDiag = (S.erase v).offDiag ∪ ({v} ×ˢ S.erase v ∪ S.erase v ×ˢ {v}) by
      conv_lhs => rw [← insert_erase hv]; simp only [offDiag_insert hvE, union_assoc], filter_union]
  have hd1 : Disjoint A (B ∪ C) := disjoint_left.2 fun p hA hBC => by
    have h := mem_offDiag.1 (mem_filter.1 hA).1
    rcases mem_union.1 hBC with hB | hC
    · exact hvE ((mem_singleton.1 (mem_product.1 (mem_filter.1 hB).1).1) ▸ h.1)
    · exact hvE ((mem_singleton.1 (mem_product.1 (mem_filter.1 hC).1).2) ▸ h.2.1)
  have hd2 : Disjoint B C := disjoint_left.2 fun p hB hC =>
    hvE ((mem_singleton.1 (mem_product.1 (mem_filter.1 hB).1).1) ▸ (mem_product.1 (mem_filter.1 hC).1).1)
  have hB : B = (wnbr n W (S.erase v) v).image (v, ·) := by
    ext ⟨a, b⟩; simp only [B, wnbr, mem_image, mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨⟨rfl, hb⟩, hp⟩ => ⟨b, ⟨hb, fun h => hvE (h ▸ hb), hp⟩, rfl, rfl⟩,
      fun ⟨_, ⟨hb, _, hp⟩, h1, h2⟩ => ⟨⟨h1.symm, h2 ▸ hb⟩, h1 ▸ h2 ▸ hp⟩⟩
  have hC : C = (wnbr n W (S.erase v) v).image (·, v) := by
    ext ⟨a, b⟩; simp only [C, wnbr, mem_image, mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨⟨ha, rfl⟩, hp⟩ => ⟨a, ⟨ha, fun h => hvE (h ▸ ha), by rwa [Sym2.eq_swap]⟩, rfl, rfl⟩,
      fun ⟨_, ⟨ha, _, hp⟩, h1, h2⟩ => ⟨⟨h1 ▸ ha, h2.symm⟩, by rw [← h1, ← h2, Sym2.eq_swap]; exact hp⟩⟩
  rw [hsp, card_union_of_disjoint hd1, card_union_of_disjoint hd2, hB, hC,
    card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]; dsimp [A]; omega

lemma two_choose (a : ℕ) : 2 * a.choose 2 = a * (a - 1) := by
  rw [Nat.choose_two_right]; rcases Nat.mod_two_eq_zero_or_one a with h | h
  · have : 2 ∣ a * (a - 1) := (by omega : 2 ∣ a).mul_right _; omega
  · have : 2 ∣ a * (a - 1) := (by omega : 2 ∣ a - 1).mul_left _; omega

lemma exists_dense (n : ℕ) (W : Set (Sym2 (Fin n))) {k : ℕ} (hk : 2 ≤ k) :
    ∀ c (S : Finset (Fin n)), S.card ≤ c →
      (opair n W S).card > 2 * ((S.card - (k - 1)) * (k - 2) + (k - 1).choose 2) →
      ∃ S' : Finset (Fin n), S'.Nonempty ∧ ∀ v ∈ S', (wnbr n W S' v).card ≥ k - 1 := fun c => by
  induction c with
  | zero => intro S hSc hcard; rw [card_eq_zero.1 (Nat.le_zero.1 hSc)] at hcard; simp [opair] at hcard
  | succ c ih =>
    intro S hSc hcard
    rcases Nat.lt_or_ge S.card k with hsk | hsk
    · have h2 : (opair n W S).card ≤ S.card * (S.card - 1) := (card_le_card (filter_subset (fun p : Fin n × Fin n => s(p.1, p.2) ∉ W) S.offDiag)).trans_eq (by rw [offDiag_card, ← Nat.mul_sub_one])
      have h4 := Nat.mul_le_mul (by omega : S.card ≤ k - 1) (by omega : S.card - 1 ≤ (k - 1) - 1)
      have := two_choose (k - 1); omega
    · by_cases hA : ∀ v ∈ S, (wnbr n W S v).card ≥ k - 1
      · obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < (opair n W S).card)
        exact ⟨S, ⟨p.1, (mem_offDiag.1 (mem_filter.1 hp).1).1⟩, hA⟩
      · push Not at hA; obtain ⟨v, hvS, hdeg⟩ := hA
        have hEq : wnbr n W (S.erase v) v = wnbr n W S v := by
          ext w; simp only [wnbr, mem_filter]
          exact ⟨fun ⟨hw, h1, h2⟩ => ⟨(mem_erase.1 hw).2, h1, h2⟩, fun ⟨hw, h1, h2⟩ => ⟨mem_erase.2 ⟨h1.symm, hw⟩, h1, h2⟩⟩
        have hc := opair_erase n W hvS; rw [hEq] at hc
        have hcardE : (S.erase v).card = S.card - 1 := card_erase_of_mem hvS
        have hXY : (S.card - (k - 1)) * (k - 2) = ((S.erase v).card - (k - 1)) * (k - 2) + (k - 2) := by
          rw [hcardE, show S.card - (k - 1) = (S.card - 1 - (k - 1)) + 1 by omega]; ring
        exact ih (S.erase v) (by omega) (by omega)

lemma mem_map_edgeSet {α β : Type*} {G : SimpleGraph α} {f : α → β} (hf : Function.Injective f) {e : Sym2 β} :
    e ∈ (G.map f).edgeSet ↔ ∃ a b, G.Adj a b ∧ e = s(f a, f b) := by
  constructor
  · intro he
    obtain ⟨e', he'₁, he'₂⟩ := (Set.mem_image ..).1 (by rwa [← SimpleGraph.edgeSet_map (⟨f, hf⟩ : α ↪ β)] : e ∈ _)
    obtain ⟨q, rfl⟩ := Sym2.mk_surjective e'
    exact ⟨q.1, q.2, (SimpleGraph.mem_edgeSet _).1 he'₁, he'₂.symm⟩
  · rintro ⟨a, b, hadj, rfl⟩; exact (SimpleGraph.mem_edgeSet _).2 (SimpleGraph.map_adj_apply' hadj fun h => hadj.ne (hf h))

lemma embed_aux (n : ℕ) (W : Set (Sym2 (Fin n))) (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∀ c (α : Type) [Fintype α], Fintype.card α ≤ c → (∀ v ∈ S, (wnbr n W S v).card ≥ Fintype.card α - 1) →
      ∀ (T : SimpleGraph α), T.IsTree → ∃ f : α → Fin n, Function.Injective f ∧ (∀ a, f a ∈ S) ∧
        ∀ a b, T.Adj a b → f a ≠ f b ∧ s(f a, f b) ∉ W := fun c => by
  induction c with
  | zero => intro α _ hc _ _ hT; exact absurd (Fintype.card_pos_iff.2 hT.connected.nonempty) (by omega)
  | succ c ih =>
    intro α _ hc hdeg T hT
    rcases Nat.lt_or_ge (Fintype.card α) 2 with h2 | h2
    · have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.1 (by omega)
      obtain ⟨v, hv⟩ := hS
      exact ⟨fun _ => v, fun _ _ _ => Subsingleton.elim .., fun _ => hv, fun _ _ hab => absurd (Subsingleton.elim ..) hab.ne⟩
    · have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.1 h2
      obtain ⟨ℓ, hdegℓ⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨p, hadj, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hdegℓ
      have hpℓc : p ∈ ({ℓ}ᶜ : Set α) := fun h => hadj.ne' (Set.mem_singleton_iff.1 h)
      have hT' : (T.induce {ℓ}ᶜ).IsTree := ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdegℓ, hT.isAcyclic.induce _⟩
      have hcard' : Fintype.card ↥({ℓ}ᶜ : Set α) = Fintype.card α - 1 := by
        change Fintype.card {x : α // ¬ x = ℓ} = Fintype.card α - 1; rw [Fintype.card_subtype_compl]; simp
      obtain ⟨f', hf'inj, hf'S, hf'e⟩ := ih ↥({ℓ}ᶜ : Set α) (by omega) (fun v hv => by have := hdeg v hv; omega) (T.induce {ℓ}ᶜ) hT'
      obtain ⟨w, hwmem, hwF⟩ : ∃ w ∈ wnbr n W S (f' ⟨p, hpℓc⟩), w ∉ univ.image f' := by
        by_contra hcon; push Not at hcon
        have hsub : wnbr n W S (f' ⟨p, hpℓc⟩) ⊆ (univ.image f').erase (f' ⟨p, hpℓc⟩) := fun x hx =>
          mem_erase.2 ⟨(mem_filter.1 hx).2.1.symm, hcon x hx⟩
        have h1 := card_le_card hsub
        rw [card_erase_of_mem (mem_image.2 ⟨_, mem_univ _, rfl⟩)] at h1
        have h2 := card_image_le (s := (univ : Finset ↥({ℓ}ᶜ : Set α))) (f := f'); rw [card_univ] at h2
        have := hdeg (f' ⟨p, hpℓc⟩) (hf'S ⟨p, hpℓc⟩); omega
      have hwN := (mem_filter.1 hwmem).2
      have hmemP (a : α) (h : a ≠ ℓ) : a ∈ ({ℓ}ᶜ : Set α) := fun hh => h (Set.mem_singleton_iff.1 hh)
      refine ⟨fun a => if h : a = ℓ then w else f' ⟨a, hmemP a h⟩, ?_, ?_, ?_⟩
      · intro a b hab; by_cases ha : a = ℓ <;> by_cases hb : b = ℓ
        · exact ha.trans hb.symm
        · simp only [dif_pos ha, dif_neg hb] at hab; exact absurd (hab ▸ mem_image.2 ⟨_, mem_univ _, rfl⟩) hwF
        · simp only [dif_neg ha, dif_pos hb] at hab; exact absurd (hab.symm ▸ mem_image.2 ⟨_, mem_univ _, rfl⟩) hwF
        · simp only [dif_neg ha, dif_neg hb] at hab; exact Subtype.ext_iff.1 (hf'inj hab)
      · intro a; by_cases ha : a = ℓ
        · simp only [dif_pos ha]; exact (mem_filter.1 hwmem).1
        · simp only [dif_neg ha]; exact hf'S _
      · intro a b hab; by_cases ha : a = ℓ
        · have hb : b ≠ ℓ := fun h => hab.ne (ha.trans h.symm)
          simp only [dif_pos ha, dif_neg hb]
          rw [congrArg f' (show (⟨b, hb⟩ : ↥({ℓ}ᶜ : Set α)) = ⟨p, hpℓc⟩ from Subtype.ext (huniq b (ha ▸ hab)))]
          exact ⟨hwN.1.symm, by rw [Sym2.eq_swap]; exact hwN.2⟩
        · by_cases hb : b = ℓ
          · simp only [dif_neg ha, dif_pos hb]
            rw [congrArg f' (show (⟨a, ha⟩ : ↥({ℓ}ᶜ : Set α)) = ⟨p, hpℓc⟩ from Subtype.ext (huniq a (hb ▸ hab).symm))]
            exact hwN
          · simp only [dif_neg ha, dif_neg hb]; exact hf'e _ _ ((SimpleGraph.induce_adj ..).2 hab)

lemma pack_aux (n m : ℕ) (hm2 : 2 * m ^ 2 ≤ n ^ 2) (hmn : m ≤ n) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hT : ∀ k, k ∈ Set.Icc 2 m → (T k).IsTree) :
    ∀ d k : ℕ, 2 ≤ k → k + d = m + 1 →
      ∃ (W : Set (Sym2 (Fin n))) (g : (j : Set.Icc k m) → Fin ↑j → Fin n), W.Finite ∧
        (∀ j : Set.Icc k m, Function.Injective (g j)) ∧ (∀ j : Set.Icc k m, ((T ↑j).map (g j)).edgeSet ⊆ W) ∧
        (∀ j l : Set.Icc k m, (↑j : ℕ) < (↑l : ℕ) → Disjoint ((T ↑j).map (g j)).edgeSet ((T ↑l).map (g l)).edgeSet) ∧
        W.ncard + (k - 1).choose 2 ≤ m.choose 2 := fun d => by
  induction d with
  | zero =>
    intro k hk hkdm
    have hIcc : ∀ j : Set.Icc k m, False := fun j => by have := Set.mem_Icc.1 j.2; omega
    exact ⟨∅, fun j _ => (hIcc j).elim, Set.finite_empty, fun j => (hIcc j).elim, fun j => (hIcc j).elim,
      fun j _ _ => (hIcc j).elim, by rw [show k = m + 1 by omega]; simp⟩
  | succ d ih =>
    intro k hk hkdm
    obtain ⟨W', g', hW'fin, hinj', hsub', hdisj', hinv'⟩ := ih (k + 1) (by omega) (by omega)
    have hkm : k ≤ m := by omega
    have hinv : W'.ncard + k.choose 2 ≤ m.choose 2 := by simpa using hinv'
    have hkey : m * (m - 1) + 2 * (n - k + 1) * (k - 2) + (k - 1) * (k - 2) < n * (n - 1) + k * (k - 1) := by
      have h2' : 2 * (m : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by exact_mod_cast hm2
      have hmn' : (m : ℤ) ≤ n := by exact_mod_cast hmn
      have hm2' : (2 : ℤ) ≤ m := by exact_mod_cast (hk.trans hkm)
      have hm1 : 1 ≤ m := by omega
      have hn1 : 1 ≤ n := by omega
      have hk1 : 1 ≤ k := by omega
      have hkn : k ≤ n := by omega
      zify [hm1, hn1, hk1, hk, hkn]; nlinarith only [h2', hmn', hm2', sq_nonneg (2 * (k : ℤ) - n - 2)]
    have hu : n * n - n ≤ (opair n W' univ).card + 2 * W'.ncard := by
      let lo := (univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ s(p.1, p.2) ∈ W'
      let hi := (univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1 ∧ s(p.1, p.2) ∈ W'
      have hsp : (univ : Finset (Fin n)).offDiag.filter (fun p => s(p.1, p.2) ∈ W') = lo ∪ hi := by
        ext ⟨a, b⟩; simp only [lo, hi, mem_union, mem_filter, mem_offDiag, mem_product, mem_univ, and_true, true_and]
        rcases lt_trichotomy a b with h | rfl | h
        · simp [h, h.ne, h.not_gt]
        · simp
        · simp [h, h.ne', h.not_gt]
      have hlo : lo.card ≤ W'.ncard := by
        have hinj : Set.InjOn (fun p : Fin n × Fin n => s(p.1, p.2)) (lo : Set (Fin n × Fin n)) := fun a ha b hb h => by
          have ha' := (mem_filter.1 (mem_coe.1 ha)).2.1; have hb' := (mem_filter.1 (mem_coe.1 hb)).2.1
          rcases Sym2.eq_iff.1 h with ⟨r1, r2⟩ | ⟨r1, r2⟩
          · exact Prod.ext r1 r2
          · omega
        rw [← card_image_of_injOn hinj, ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun e he => by obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_coe.1 he); exact (mem_filter.1 hp).2.2) hW'fin
      have hhi : hi.card = lo.card := by
        have hsw : hi = lo.image Prod.swap := by
          ext ⟨a, b⟩; simp only [lo, hi, mem_image, mem_filter, mem_product, mem_univ, true_and]
          exact ⟨fun ⟨h1, h2⟩ => ⟨(b, a), ⟨h1, by rwa [Sym2.eq_swap]⟩, rfl⟩, fun ⟨⟨c, d⟩, ⟨h1, h2⟩, he⟩ => by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact ⟨h1, by rwa [Sym2.eq_swap]⟩⟩
        rw [hsw, card_image_of_injective _ Prod.swap_injective]
      have hused : ((univ : Finset (Fin n)).offDiag.filter fun p => s(p.1, p.2) ∈ W').card ≤ 2 * W'.ncard := by
        rw [hsp]; have := card_union_le lo hi; omega
      have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)).offDiag) fun p => s(p.1, p.2) ∈ W'
      rw [offDiag_card, card_univ, Fintype.card_fin] at hpart; change _ + (opair n W' univ).card = _ at hpart; omega
    have hsupply : (opair n W' univ).card > 2 * (((univ : Finset (Fin n)).card - (k - 1)) * (k - 2) + (k - 1).choose 2) := by
      rw [card_univ, Fintype.card_fin]
      rw [Nat.mul_assoc] at hkey
      have hnn : n * (n - 1) = n * n - n := by rw [Nat.mul_sub, Nat.mul_one]
      have hbr : (n - k + 1) * (k - 2) = (n - (k - 1)) * (k - 2) := by rw [show n - k + 1 = n - (k - 1) by omega]
      have := two_choose k; have := two_choose m
      have := (two_choose (k - 1)).trans (congrArg ((k - 1) * ·) (by omega : k - 1 - 1 = k - 2)); omega
    obtain ⟨S', hS'ne, hS'deg⟩ := exists_dense n W' hk n univ (by simp) hsupply
    obtain ⟨f_k, hfkinj, _, hfkedges⟩ := embed_aux n W' S' hS'ne k (Fin k) (by simp) (fun v hv => by rw [Fintype.card_fin]; exact hS'deg v hv) (T k) (hT k ⟨hk, hkm⟩)
    have hdisjW : Disjoint W' ((T k).map f_k).edgeSet := Set.disjoint_left.2 fun _ heW hB => by
      obtain ⟨a, b, hadj, rfl⟩ := (mem_map_edgeSet hfkinj).1 hB; exact (hfkedges a b hadj).2 heW
    have hB : ((T k).map f_k).edgeSet.ncard ≤ k - 1 := by
      have h1 : ((T k).map f_k).edgeSet ⊆ Sym2.map f_k '' (T k).edgeSet := fun e he => by
        obtain ⟨a, b, hab, rfl⟩ := (mem_map_edgeSet hfkinj).1 he; exact ⟨s(a, b), hab, rfl⟩
      have h3 := (hT k ⟨hk, hkm⟩).card_edgeFinset
      rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, Fintype.card_fin] at h3
      exact (Set.ncard_le_ncard h1 (Set.toFinite _)).trans ((Set.ncard_image_le).trans (by omega))
    have h3 : k.choose 2 = (k - 1).choose 2 + (k - 1) := by
      have h : (k - 1 + 1).choose 2 = (k - 1).choose 1 + (k - 1).choose 2 := Nat.choose_succ_succ (k - 1) 1
      rw [show k - 1 + 1 = k by omega, Nat.choose_one_right] at h; omega
    have hmem2 (jv : ℕ) (hjv : jv ∈ Set.Icc k m) (hj : jv ≠ k) : jv ∈ Set.Icc (k + 1) m := ⟨by have := hjv.1; omega, hjv.2⟩
    refine ⟨W' ∪ ((T k).map f_k).edgeSet, fun j x => if hj : (↑j : ℕ) = k then f_k (Fin.cast hj x) else g' ⟨↑j, hmem2 ↑j j.2 hj⟩ x,
      hW'fin.union (Set.toFinite _), ?_, ?_, ?_, by rw [Set.ncard_union_eq hdisjW]; omega⟩
    · intro ⟨jv, hjv⟩; by_cases hj : jv = k
      · intro a b hab; simp only [dif_pos hj] at hab; exact (Fin.cast_inj hj).1 (hfkinj hab)
      · intro a b hab; simp only [dif_neg hj] at hab; exact hinj' ⟨jv, hmem2 jv hjv hj⟩ hab
    · intro ⟨jv, hjv⟩ e he; by_cases hj : jv = k
      · simp only [dif_pos hj] at he; subst hj; exact Or.inr he
      · simp only [dif_neg hj] at he; exact Or.inl (hsub' ⟨jv, hmem2 jv hjv hj⟩ he)
    · intro ⟨jv, hjv⟩ ⟨lv, hlv⟩ hjl
      have hlne : lv ≠ k := by have := hjv.1; have := hlv.1; change jv < lv at hjl; omega
      by_cases hj : jv = k
      · simp only [dif_pos hj, dif_neg hlne]; subst hj
        exact Set.disjoint_left.2 fun _ heB hL => by
          obtain ⟨a, b, hadj, rfl⟩ := (mem_map_edgeSet hfkinj).1 heB; exact (hfkedges a b hadj).2 (hsub' ⟨lv, hmem2 lv hlv hlne⟩ hL)
      · simp only [dif_neg hj, dif_neg hlne]; exact hdisj' ⟨jv, hmem2 jv hjv hj⟩ ⟨lv, hmem2 lv hlv hlne⟩ hjl

end OMA.E743

theorem OMA.solution : type_of% @Erdos743.erdos_743.variants.bollobas := fun n T hT => by
  let m := ⌊(n : ℝ) / Real.sqrt 2⌋₊
  have hfl : (m : ℝ) ≤ n / Real.sqrt 2 := Nat.floor_le (by positivity)
  have hmle : m ≤ n := by exact_mod_cast hfl.trans (div_le_self (by positivity) Real.one_lt_sqrt_two.le)
  have hm2 : 2 * m ^ 2 ≤ n ^ 2 := by
    have hsq := (sq_le_sq₀ (Nat.cast_nonneg m) (by positivity)).2 hfl
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    exact_mod_cast (by linarith : (2 : ℝ) * m ^ 2 ≤ n ^ 2)
  by_cases hm : 2 ≤ m
  · obtain ⟨_, g, _, hinj, _, hdisj, _⟩ := OMA.E743.pack_aux n m hm2 hmle T hT (m - 1) 2 le_rfl (by omega)
    exact ⟨g, hinj, hdisj⟩
  · have hIcc : ∀ j : Set.Icc 2 m, False := fun j => by have h1 := j.2.1; have h2 := j.2.2; dsimp [m] at h1 h2 hm; omega
    exact ⟨fun j _ => (hIcc j).elim, fun j => (hIcc j).elim, fun j _ _ => (hIcc j).elim⟩

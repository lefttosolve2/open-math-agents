import OMAReductions.R_Erdos1020_erdos_1020_R2

-- Reduction Erdos1020.erdos_1020.R2.H1.R2 of step Erdos1020.erdos_1020.R2.H1
-- Credit: @jaredsaintaubin
/-!
# Uniform clique stability and a low-degree criterion

H1 proves the sharp bound from a dense core, with the same tolerance
at every rank and matching size. H2 asks for a single low-degree
point in a shifted maximum that violates the conjecture. Every tail
point then has low degree, forcing the core to be dense enough for H1.
Induction on the matching size makes the sharp bound available in H2
on every smaller restriction still in the strict clique range.

The crossover and shifting arguments are from @aptimass's R2
reduction, which credits @Mapika for its permutation argument.
-/

namespace OMA.R_Erdos1020_erdos_1020_R2_H1_R2
open Finset Erdos1020 OMA.R_Erdos1020_erdos_1020_R2

section Restrict
variable {α : Type*} [DecidableEq α]

lemma fin_copy (Y : Finset α) (F : Finset (Finset α)) (r k : ℕ)
    (h : ¬ ((Y.powersetCard r).filter (· ∈ F)).HasHypergraphMatching k) :
    ∃ G : Finset (Finset (Fin Y.card)), (∀ A ∈ G, A.card = r) ∧
      ¬ G.HasHypergraphMatching k ∧ G.card = ((Y.powersetCard r).filter (· ∈ F)).card := by
  classical
  let e : Fin Y.card ↪ α := Y.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ Y))
  have he : univ.map e = Y := by
    ext i
    rw [mem_map]
    constructor
    · rintro ⟨j,_,rfl⟩
      exact (Y.equivFin.symm j).property
    · intro hi
      refine ⟨Y.equivFin ⟨i,hi⟩, mem_univ _, ?_⟩
      change (Y.equivFin.symm (Y.equivFin ⟨i,hi⟩)).val = i
      rw [Equiv.symm_apply_apply]
  let G := ((univ : Finset (Fin Y.card)).powersetCard r).filter (fun T => T.map e ∈ F)
  have heq : (Y.powersetCard r).filter (· ∈ F) = G.map (mapEmbedding e).toEmbedding := by
    conv => lhs; arg 2; rw [← he]
    rw [powersetCard_map, filter_map]
    rfl
  refine ⟨G, fun A hA => (mem_powersetCard.mp (mem_filter.mp hA).1).2, ?_, ?_⟩
  · rintro ⟨M,hM,hc,hpair⟩
    apply h
    rw [heq]
    refine ⟨M.map (mapEmbedding e).toEmbedding, map_subset_map.mpr hM,
      by rw [card_map,hc], ?_⟩
    intro A hA B hB hab
    obtain ⟨U,hU,rfl⟩ := mem_map.mp hA
    obtain ⟨V,hV,rfl⟩ := mem_map.mp hB
    exact (disjoint_map e).mpr (hpair hU hV (fun eq => hab (by rw [eq])))
  · rw [heq,card_map]

variable {n r s k : ℕ} {G : Finset (Finset (Fin n))}

lemma avoiding_eq (hu : ∀ E ∈ G, E.card = r) (Z : Finset (Fin n)) :
    G.filter (Disjoint Z) = ((Zᶜ).powersetCard r).filter (· ∈ G) := by
  ext T
  simp only [mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨hf,hd⟩
    exact ⟨⟨fun i hi => mem_compl.mpr (fun his => disjoint_left.mp hd his hi),hu T hf⟩,hf⟩
  · rintro ⟨⟨ht,_⟩,hf⟩
    exact ⟨hf,disjoint_compl_right.mono_right ht⟩

lemma avoiding_limit (hu : ∀ E ∈ G, E.card = r) (Z : Finset (Fin n))
    (hf : ¬ (G.filter (Disjoint Z)).HasHypergraphMatching k) :
    (G.filter (Disjoint Z)).card ≤ f (n-Z.card) r k := by
  rw [avoiding_eq hu Z] at hf ⊢
  obtain ⟨H,hH,hn,hc⟩ := fin_copy Zᶜ G r k hf
  have hh := le_f (r := r) H (fun E hE => mem_powersetCard.mpr ⟨subset_univ _,hH E hE⟩) hn
  rw [hc,card_compl,Fintype.card_fin] at hh
  exact hh

end Restrict
end OMA.R_Erdos1020_erdos_1020_R2_H1_R2

namespace OMA.R_Erdos1020_erdos_1020_R2_H1_R2
open Finset Erdos1020 OMA.R_Erdos1020_erdos_1020_R2

section Extremal
variable {α : Type*} [DecidableEq α]

/-- Extend disjoint edges by a single nonempty edge. -/
lemma extend_edges {F M : Finset (Finset α)} {A : Finset α} {s : ℕ}
    (hA : A ∈ F) (hne : A.Nonempty) (hM : M ⊆ F) (hc : M.card = s)
    (hpair : (M : Set (Finset α)).Pairwise Disjoint)
    (hd : ∀ B ∈ M, Disjoint A B) : F.HasHypergraphMatching (s+1) := by
  have ha : A ∉ M := fun h => hne.ne_empty ((disjoint_self_iff_empty A).mp (hd A h))
  refine ⟨insert A M, insert_subset hA hM, by rw [card_insert_of_notMem ha,hc], ?_⟩
  rw [coe_insert, Set.pairwise_insert_of_symm]
  exact ⟨hpair,fun B hB _ => hd B hB⟩


variable {n r s : ℕ}

theorem exists_saturated (F : Finset (Finset (Fin n)))
    (hF : ∀ E ∈ F, E.card = r) (hf : ¬ F.HasHypergraphMatching (s+1)) :
    ∃ G : Finset (Finset (Fin n)), (∀ E ∈ G, E.card = r) ∧ ¬ G.HasHypergraphMatching (s+1) ∧
      (∀ H : Finset (Finset (Fin n)), (∀ E ∈ H, E.card = r) →
      ¬ H.HasHypergraphMatching (s+1) → H.card ≤ G.card) ∧ (∀ T : Finset (Fin n), ∀ i j : Fin n, i < j → i ∉ T → j ∉ T →
      insert j T ∈ G → insert i T ∈ G) ∧ F.card ≤ G.card := by
  classical
  let C := (univ : Finset (Finset (Finset (Fin n)))).filter fun H =>
    (∀ E ∈ H, E.card = r) ∧ ¬ H.HasHypergraphMatching (s+1)
  have hFC : F ∈ C := mem_filter.mpr ⟨mem_univ _,hF,hf⟩
  obtain ⟨H,hH,hmax⟩ := exists_max_image C card ⟨F,hFC⟩
  obtain ⟨_,hu,hn⟩ := mem_filter.mp hH
  obtain ⟨G,hc,hg,hgf,hs⟩ := Shifting.exists_shifted r (s+1) H hu hn
  refine ⟨G,hg,hgf,?_,?_,hc.symm ▸ hmax F hFC⟩
  · intro K hk hnk
    rw [hc]
    exact hmax K (mem_filter.mpr ⟨mem_univ _,hk,hnk⟩)
  · intro T i j hij hi hj h
    have hh := Shifting.shifted_mem G hs (insert j T) h i j hij
      (by simp [hij.ne,hi]) (mem_insert_self _ _)
    have eq : (insert j T ∪ {i}) \ {j} = insert i T := by
      ext x
      by_cases he : x = j
      · subst x
        simp [hij.ne',hj]
      · simp [he]
    rwa [eq] at hh

variable {G : Finset (Finset (Fin n))}

lemma blocker (hu : ∀ E ∈ G, E.card = r)
    (hf : ¬ G.HasHypergraphMatching (s+1))
    (hm : ∀ H : Finset (Finset (Fin n)), (∀ E ∈ H, E.card = r) →
      ¬ H.HasHypergraphMatching (s+1) → H.card ≤ G.card) (A : Finset (Fin n)) (ha : A.card = r)
    (hA : A ∉ G) :
    ∃ M ⊆ G, M.card = s ∧ (M : Set (Finset (Fin n))).Pairwise Disjoint ∧
      ∀ E ∈ M, Disjoint A E := by
  have hm : (insert A G).HasHypergraphMatching (s+1) := by
    by_contra hf
    have hh := hm (insert A G) (by
      intro E hE
      rcases mem_insert.mp hE with rfl|hE
      · exact ha
      · exact hu _ hE) hf
    rw [card_insert_of_notMem hA] at hh
    omega
  obtain ⟨M,hM,hc,hd⟩ := hm
  have hAM : A ∈ M := by
    by_contra hn
    apply hf
    refine ⟨M, ?_,hc,hd⟩
    intro E he
    exact (mem_insert.mp (hM he)).resolve_left fun eq => hn (eq ▸ he)
  refine ⟨M.erase A, ?_, by rw [card_erase_of_mem hAM,hc]; omega, ?_, ?_⟩
  · intro E hE
    exact (mem_insert.mp (hM (mem_of_mem_erase hE))).resolve_left (mem_erase.mp hE).1
  · intro E he B hb
    exact hd (mem_of_mem_erase he) (mem_of_mem_erase hb)
  · intro E he
    exact hd hAM (mem_of_mem_erase he) (mem_erase.mp he).1.symm

/-- Edges containing a tail label can use any other label instead. -/
theorem tail_exchange (hu : ∀ E ∈ G, E.card = r)
    (hf : ¬ G.HasHypergraphMatching (s+1))
    (hm : ∀ H : Finset (Finset (Fin n)), (∀ E ∈ H, E.card = r) →
      ¬ H.HasHypergraphMatching (s+1) → H.card ≤ G.card)
    (hsh : ∀ T : Finset (Fin n), ∀ i j : Fin n, i < j → i ∉ T → j ∉ T →
      insert j T ∈ G → insert i T ∈ G) (hr : 1 ≤ r)
    (T : Finset (Fin n)) (ht : T.card + 1 = r) (i j : Fin n) (hi : i ∉ T) (hj : j ∉ T)
    (hlate : r*(s+1)-1 ≤ j.val) (hT : insert j T ∈ G) : insert i T ∈ G := by
  by_contra hn
  obtain ⟨M,hM,hc,hpair,hd⟩ := blocker hu hf hm (insert i T) (by rw [card_insert_of_notMem hi,ht]) hn
  let U := M.biUnion id ∪ T
  have hu : U.card ≤ s*r + T.card := by
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    calc
      (M.biUnion id).card ≤ ∑ E ∈ M, E.card := card_biUnion_le
      _ = ∑ _ ∈ M, r := sum_congr rfl fun E he => hu E (hM he)
      _ = s*r := by rw [sum_const,hc,smul_eq_mul]
  have hroom : U.card < ((univ : Finset (Fin n)).filter (fun x => x.val < j.val+1)).card := by
    rw [Shifting.card_lt _ (by omega)]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm r s] at hlate
    omega
  obtain ⟨x,hx,hxU⟩ := exists_mem_notMem_of_card_lt_card hroom
  have hxT : x ∉ T := fun hh => hxU (mem_union_right _ hh)
  have he : insert x T ∈ G := by
    have hle : x ≤ j := Nat.le_of_lt_succ (mem_filter.mp hx).2
    rcases hle.eq_or_lt with h'|h'
    · rwa [h']
    exact hsh T x j h' hxT hj hT
  apply hf
  apply extend_edges he (by exact ⟨x,mem_insert_self _ _⟩) hM hc hpair
  intro E hE
  rw [disjoint_insert_left]
  refine ⟨fun hxe => hxU (mem_union_left _ (mem_biUnion.mpr ⟨E,hE,hxe⟩)), ?_⟩
  exact (hd E hE).mono_left (subset_insert _ _)


end Extremal

end OMA.R_Erdos1020_erdos_1020_R2_H1_R2

namespace OMA.R_Erdos1020_erdos_1020_R2_H1_R2
open Finset Erdos1020 OMA.R_Erdos1020_erdos_1020_R2

/-- In a clique-dominated host, it suffices that one candidate core be
almost complete. The same tolerance applies to all three parameters. -/
def H1 : Prop :=
  ∀ r s n : ℕ, 3 ≤ r → ∀ G : Finset (Finset (Fin n)),
    (∀ E ∈ G, E.card = r) → ¬ G.HasHypergraphMatching (s+1) →
    ∀ Y : Finset (Fin n), Y.card+1 = r*(s+1) → 2*(n-Y.card) ≤ s →
      n.choose r-(n-s).choose r ≤ Y.card.choose r →
      10^60*(Y.card.choose r - (G.filter (· ⊆ Y)).card) ≤ Y.card.choose r →
        G.card ≤ Y.card.choose r

/-- Find one point of low degree in a hypothetical extremal violation.
Every restriction of smaller matching number in the strict clique range
already satisfies its sharp bound. The final labels are interchangeable. -/
def H2 : Prop :=
  ∀ r s n : ℕ, 3 ≤ r → 4 ≤ s → r*(s+1) < n → n < r*(s+1)+s/2 →
    n.choose r-(n-s).choose r < (r*(s+1)-1).choose r →
    (r*(s+1)-1).choose r ≤ (n+1).choose r-(n+1-s).choose r →
    ∀ G : Finset (Finset (Fin n)), (∀ E ∈ G, E.card = r) →
      ¬ G.HasHypergraphMatching (s+1) → (r*(s+1)-1).choose r < G.card →
      (∀ H : Finset (Finset (Fin n)), (∀ E ∈ H, E.card = r) →
        ¬ H.HasHypergraphMatching (s+1) → H.card ≤ G.card) →
      (∀ T : Finset (Fin n), ∀ i j : Fin n, i < j ∨ r*(s+1)-1 ≤ j.val →
        i ∉ T → j ∉ T → insert j T ∈ G → insert i T ∈ G) →
      (∀ b, b < s → ∀ Z : Finset (Fin n),
        (n-Z.card).choose r - (n-Z.card-b).choose r < (r*(b+1)-1).choose r →
        ¬ (G.filter (Disjoint Z)).HasHypergraphMatching (b+1) →
        (G.filter (Disjoint Z)).card ≤ (r*(b+1)-1).choose r) →
      ∃ i : Fin n, 10^60*(n-(r*(s+1)-1))*(G.filter (i ∈ ·)).card ≤ (r*(s+1)-1).choose r

lemma compare_degrees {n : ℕ} (G : Finset (Finset (Fin n))) (i j : Fin n)
    (h : ∀ T : Finset (Fin n), i ∉ T → j ∉ T → insert j T ∈ G → insert i T ∈ G) :
    (G.filter (j ∈ ·)).card ≤ (G.filter (i ∈ ·)).card := by
  let f := fun E : Finset (Fin n) => if i ∈ E then E else insert i (E.erase j)
  let g := fun E : Finset (Fin n) => if j ∈ E then E else insert j (E.erase i)
  have inv : ∀ E ∈ G.filter (j ∈ ·), g (f E) = E := by
    intro E hE
    have hj := (mem_filter.mp hE).2
    by_cases hi : i ∈ E
    · simp [g,f,hi,hj]
    have hne : j ≠ i := fun he => hi (he ▸ hj)
    have ha : i ∉ E.erase j := fun he => hi (mem_of_mem_erase he)
    simp [g,f,hi,hne,ha,insert_erase hj]
  apply card_le_card_of_injOn f
  · intro E hE
    obtain ⟨he,hj⟩ := mem_filter.mp hE
    by_cases hi : i ∈ E
    · change f E ∈ G.filter (i ∈ ·)
      simpa only [f,if_pos hi] using (show E ∈ G.filter (i ∈ ·) from mem_filter.mpr ⟨he,hi⟩)
    unfold f
    rw [if_neg hi]
    refine mem_filter.mpr ⟨h _ (fun hh => hi (mem_of_mem_erase hh)) (notMem_erase _ _) ?_,
      mem_insert_self _ _⟩
    rwa [insert_erase hj]
  intro E hE T hT he
  rw [← inv E hE,← inv T hT,he]

lemma few_outside {n : ℕ} (G : Finset (Finset (Fin n))) (Y : Finset (Fin n)) (i : Fin n)
    (h : ∀ j ∈ Yᶜ, (G.filter (j ∈ ·)).card ≤ (G.filter (i ∈ ·)).card) :
    G.card ≤ (G.filter (· ⊆ Y)).card+(n-Y.card)*(G.filter (i ∈ ·)).card := by
  have he := card_filter_add_card_filter_not (s:=G) (· ⊆ Y)
  have hu : G.filter (fun E => ¬ E ⊆ Y) ⊆ Yᶜ.biUnion (fun j => G.filter (j ∈ ·)) := by
    intro E hE
    obtain ⟨hG,hmiss⟩ := mem_filter.mp hE
    obtain ⟨j,hj,hy⟩ := not_subset.mp hmiss
    exact mem_biUnion.mpr ⟨j,mem_compl.mpr hy,mem_filter.mpr ⟨hG,hj⟩⟩
  have hh := (card_le_card hu).trans (card_biUnion_le.trans (sum_le_sum h))
  rw [sum_const,card_compl,Fintype.card_fin,smul_eq_mul] at hh
  omega

lemma at_switch (h1 : H1) (h2 : H2) (s : ℕ)
    (ih : ∀ b, b < s → ∀ p m : ℕ, 3 ≤ p →
      m.choose p - (m-b).choose p < (p*(b+1)-1).choose p →
      f m p (b+1) ≤ (p*(b+1)-1).choose p)
    (r n : ℕ) (hr : 3 ≤ r) (hs : 4 ≤ s) (hn : r*(s+1) < n) (ht : n < r*(s+1)+s/2)
    (hd : n.choose r-(n-s).choose r < (r*(s+1)-1).choose r)
    (hnext : (r*(s+1)-1).choose r ≤ (n+1).choose r-(n+1-s).choose r) :
    f n r (s+1) ≤ (r*(s+1)-1).choose r := by
  apply Shifting.f_le_forall
  intro F hF hf
  obtain ⟨G,hu,hg,hm,hsh,hc⟩ := exists_saturated F
    (fun E hE => (mem_powersetCard.mp (hF hE)).2) hf
  apply hc.trans
  by_contra! hbad
  have he (T : Finset (Fin n)) (i j : Fin n) (hl : i < j ∨ r*(s+1)-1 ≤ j.val)
      (hi : i ∉ T) (hj : j ∉ T) (h : insert j T ∈ G) : insert i T ∈ G := by
    rcases hl with hlt|hlate
    · exact hsh T i j hlt hi hj h
    have hcard := hu _ h
    rw [card_insert_of_notMem hj] at hcard
    exact tail_exchange hu hg hm hsh (by omega) T hcard i j hi hj hlate h
  obtain ⟨i,hi⟩ := h2 r s n hr hs hn ht hd hnext G hu hg hbad hm he
    (fun b hb Z hd' hf' => (avoiding_limit hu Z hf').trans (ih b hb r _ hr hd'))
  let Y := (univ : Finset (Fin n)).filter (fun j => j.val < r*(s+1)-1)
  have hy : Y.card = r*(s+1)-1 := Shifting.card_lt _ (by omega)
  have hlo : 0 < r*(s+1) := Nat.mul_pos (by omega) (by omega)
  have hout := few_outside G Y i (by
    intro j hj
    exact compare_degrees G i j (fun T => he T i j (Or.inr
      (le_of_not_gt fun h => mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,h⟩)))))
  rw [hy] at hout
  have hsmall : 10^60 * ((r*(s+1)-1).choose r - (G.filter (· ⊆ Y)).card) ≤
      (r*(s+1)-1).choose r := by
    rw [mul_assoc] at hi
    exact (Nat.mul_le_mul_left _ (show (r*(s+1)-1).choose r - (G.filter (· ⊆ Y)).card ≤
      (n-(r*(s+1)-1))*(G.filter (i ∈ ·)).card by omega)).trans hi
  have hle := h1 r s n hr G hu hg Y (by omega) (by omega) (by rw [hy]; exact hd.le)
    (by rwa [hy])
  rw [hy] at hle
  exact hbad.not_ge hle

lemma all_clique (h1 : H1) (h2 : H2) (s : ℕ) :
    ∀ r n : ℕ, 3 ≤ r → n.choose r-(n-s).choose r < (r*(s+1)-1).choose r →
      f n r (s+1) ≤ (r*(s+1)-1).choose r := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro r n hr hd
    by_cases hn : n ≤ r*(s+1)
    · exact (monotone_ground _ _ _ _ hn).trans (perfect_upper _ _ (by omega) (by omega))
    by_cases hs : s = 0
    · subst s
      rw [Nat.zero_add,Nat.mul_one,Nat.choose_eq_zero_of_lt (show r-1 < r by omega)] at hd
      omega
    obtain ⟨t,ht,htop,hstar,hprev⟩ := crossover r (s+1) (by omega) (by omega)
    have hfit : s+1 ≤ r*(s+1) := Nat.le_mul_of_pos_left _ (by omega)
    have hnt : n < t := by
      by_contra! hle
      have hh := choose_increments (t-s) t r (n-t) (by omega)
      rw [show t-s+(n-t) = n-s by omega,show t+(n-t) = n by omega] at hh
      rw [show t-(s+1)+1=t-s by omega] at hstar
      have hh' := Nat.choose_le_choose r (show t-s ≤ t by omega)
      omega
    have hp := hprev (t-1) (by omega) (by omega)
    rw [show t-1-(s+1)+1=t-1-s by omega] at hp
    rw [show t-(s+1)+1=t-s by omega] at hstar
    apply (monotone_ground n (t-1) r (s+1) (by omega)).trans
    apply at_switch h1 h2 s ih _ _ hr (by omega) (by omega) (by omega) hp
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)]

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R2.H1 := by
  intro h1 h2 r k n hr hk hn _ hd _
  obtain ⟨s,rfl⟩ : ∃ s, k = s+1 := ⟨k-1,by omega⟩
  have hfit : s+1 ≤ r*(s+1) := Nat.le_mul_of_pos_left _ (by omega)
  rw [show n-(s+1)+1=n-s by omega] at hd
  exact all_clique h1 h2 s r n hr hd

end OMA.R_Erdos1020_erdos_1020_R2_H1_R2

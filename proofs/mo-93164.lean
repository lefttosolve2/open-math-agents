import OMAStatements.S_mo_93164

/-!
# Solution for mo-93164

Proves correctness and optimality of the dynamic programming recurrence `plan` for
maximizing the sum of selected Jucys-Murphy eigenvalues over standard Young tableaux
of a Ferrers diagram `S`:

1. Removing a corner box preserves `Diagram`, and every nonempty diagram has a corner.
2. Appending a corner `c` to a standard tableau on `S.erase c` yields a standard tableau
   on `S`, and conversely every standard tableau on a nonempty diagram `S` decomposes as
   `u ++ [c]` with `corner S c` and `StandardTableau (S.erase c) u`.
3. By induction on `S.card`, `planAux w h S` returns a standard tableau maximizing
   `score w`.
4. Under `YoungContentRule`, `selectedAction ρ A` acts diagonally in the Young basis with
   eigenvalues `score (selectedWeight A) t`, so `score w l` is attained on `Pi.single`
   at the optimal tableau and bounds every eigenvalue from above on `ℝ`.
-/

namespace OMA.P_mo_93164

open OMA.S_mo_93164
open Finset Module

section Combinatorics

private lemma mem_cornerList_iff {S : Shape} {b : Box} :
    b ∈ cornerList S ↔ corner S b := by
  simp only [cornerList, List.mem_filter, List.mem_map, Finset.mem_sort,
    Finset.mem_image, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro hb
    refine ⟨⟨Nat.pair b.1 b.2, ⟨b, hb.1, rfl⟩, ?_⟩, hb⟩
    ext <;> simp [Nat.unpair_pair]

private lemma exists_corner_of_nonempty {S : Shape} (hS : S.Nonempty) :
    ∃ b, corner S b := by
  obtain ⟨b, hbS, hmax⟩ := Finset.exists_max_image S (fun c => c.1 + c.2) hS
  refine ⟨b, hbS, fun c hcS h1 h2 => ?_⟩
  have hle : c.1 + c.2 ≤ b.1 + b.2 := hmax c hcS
  ext <;> omega

private lemma cornerList_ne_nil {S : Shape} (hS : S.Nonempty) :
    cornerList S ≠ [] := by
  obtain ⟨b, hb⟩ := exists_corner_of_nonempty hS
  exact List.ne_nil_of_mem (mem_cornerList_iff.mpr hb)

private lemma diagram_erase_of_corner {S : Shape} (hD : Diagram S) {c : Box}
    (hc : corner S c) : Diagram (S.erase c) := by
  intro d hd b hb1 hb2
  rw [Finset.mem_erase] at hd ⊢
  refine ⟨fun hbc => hd.1 ?_, hD d hd.2 b hb1 hb2⟩
  subst hbc
  exact hc.2 d hd.2 hb1 hb2

private lemma idxOf_append_left {l : List Box} {c b : Box} (hb : b ∈ l) :
    (l ++ [c]).idxOf b = l.idxOf b := by
  induction l with
  | nil => simp at hb
  | cons a as ih =>
    simp only [List.cons_append, List.idxOf_cons]
    by_cases hab : a = b
    · simp [hab]
    · have hb' : b ∈ as := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      simp [beq_false_of_ne hab, ih hb']

private lemma idxOf_append_right {l : List Box} {c : Box} (hc : c ∉ l) :
    (l ++ [c]).idxOf c = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have hac : a ≠ c := fun h => hc (by simp [h])
    have hc' : c ∉ as := fun h => hc (List.mem_cons_of_mem a h)
    simp only [List.cons_append, List.idxOf_cons, beq_false_of_ne hac, List.length_cons,
      ih hc']
    rfl

private lemma idxOf_lt_length {l : List Box} {b : Box} (hb : b ∈ l) :
    l.idxOf b < l.length := by
  induction l with
  | nil => simp at hb
  | cons a as ih =>
    simp only [List.idxOf_cons, List.length_cons]
    by_cases hab : a = b
    · simp [hab]
    · have hb' : b ∈ as := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      simp [beq_false_of_ne hab, ih hb']

private lemma standardTableau_length {S : Shape} {v : List Box} (hv : StandardTableau S v) :
    v.length = S.card := by
  rw [← hv.1, List.toFinset_card_of_nodup hv.2.1]

private lemma standardTableau_append_corner {S : Shape} {c : Box} {t : List Box}
    (hc : corner S c) (ht : StandardTableau (S.erase c) t) :
    StandardTableau S (t ++ [c]) := by
  have hmem_t : ∀ x, x ∈ t ↔ x ∈ S.erase c := fun x => by
    rw [← ht.1, List.mem_toFinset]
  have hc_not_t : c ∉ t := by
    rw [hmem_t]
    exact Finset.notMem_erase c S
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, hmem_t,
      Finset.mem_erase]
    constructor
    · rintro (⟨_, hxS⟩ | rfl)
      · exact hxS
      · exact hc.1
    · intro hxS
      by_cases hxc : x = c
      · right; exact hxc
      · left; exact ⟨hxc, hxS⟩
  · rw [List.nodup_append]
    refine ⟨ht.2.1, List.nodup_singleton c, fun x hx y hy hxy => ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    exact hc_not_t (hxy ▸ hx)
  · intro i j k hij hik hjk
    have hij_ne : (i, j) ≠ c := by
      intro heq
      have hsub : c.1 ≤ i ∧ c.2 ≤ k := by rw [← heq]; exact ⟨le_rfl, Nat.le_of_lt hjk⟩
      have heq2 := hc.2 (i, k) hik hsub.1 hsub.2
      rw [← heq] at heq2
      have := congr_arg Prod.snd heq2
      dsimp at this
      omega
    have hij_t : (i, j) ∈ t := (hmem_t _).mpr (Finset.mem_erase.mpr ⟨hij_ne, hij⟩)
    by_cases hikc : (i, k) = c
    · rw [hikc]
      simp only [label, idxOf_append_left hij_t, idxOf_append_right hc_not_t]
      have hlt := idxOf_lt_length hij_t
      omega
    · have hik_t : (i, k) ∈ t := (hmem_t _).mpr (Finset.mem_erase.mpr ⟨hikc, hik⟩)
      simp only [label, idxOf_append_left hij_t, idxOf_append_left hik_t]
      exact ht.2.2.1 i j k ((hmem_t _).mp hij_t) ((hmem_t _).mp hik_t) hjk
  · intro i j k hij hkj hik
    have hij_ne : (i, j) ≠ c := by
      intro heq
      have hsub : c.1 ≤ k ∧ c.2 ≤ j := by rw [← heq]; exact ⟨Nat.le_of_lt hik, le_rfl⟩
      have heq2 := hc.2 (k, j) hkj hsub.1 hsub.2
      rw [← heq] at heq2
      have := congr_arg Prod.fst heq2
      dsimp at this
      omega
    have hij_t : (i, j) ∈ t := (hmem_t _).mpr (Finset.mem_erase.mpr ⟨hij_ne, hij⟩)
    by_cases hkjc : (k, j) = c
    · rw [hkjc]
      simp only [label, idxOf_append_left hij_t, idxOf_append_right hc_not_t]
      have hlt := idxOf_lt_length hij_t
      omega
    · have hkj_t : (k, j) ∈ t := (hmem_t _).mpr (Finset.mem_erase.mpr ⟨hkjc, hkj⟩)
      simp only [label, idxOf_append_left hij_t, idxOf_append_left hkj_t]
      exact ht.2.2.2 i j k ((hmem_t _).mp hij_t) ((hmem_t _).mp hkj_t) hik

private lemma standardTableau_dropLast_corner {S : Shape} (hD : Diagram S)
    (hS : S.Nonempty) {v : List Box} (hv : StandardTableau S v) :
    ∃ u c, v = u ++ [c] ∧ corner S c ∧ StandardTableau (S.erase c) u := by
  have hvlen : v.length = S.card := standardTableau_length hv
  have hv_ne : v ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at hvlen
    have hpos : 0 < S.card := Finset.card_pos.mpr hS
    omega
  let u := v.dropLast
  let c := v.getLast hv_ne
  have hv_eq : u ++ [c] = v := List.dropLast_append_getLast hv_ne
  have hnodup : (u ++ [c]).Nodup := hv_eq ▸ hv.2.1
  have hc_not_u : c ∉ u := by
    rw [List.nodup_append] at hnodup
    intro hcu
    exact hnodup.2.2 c hcu c (List.mem_singleton_self c) rfl
  have hmem_v : ∀ x, x ∈ v ↔ x ∈ S := fun x => by
    rw [← hv.1, List.mem_toFinset]
  have hc_mem : c ∈ S := (hmem_v c).mp (hv_eq ▸ (by simp))
  have hc_corner : corner S c := by
    refine ⟨hc_mem, fun d hdS h1 h2 => ?_⟩
    by_contra hdc
    have hidx_c : v.idxOf c = u.length := by
      rw [← hv_eq]
      exact idxOf_append_right hc_not_u
    have hlt_len : ∀ e ∈ S, v.idxOf e < u.length + 1 := by
      intro e heS
      have hev : e ∈ v := (hmem_v e).mpr heS
      have hlen : v.length = u.length + 1 := by
        rw [← hv_eq, List.length_append, List.length_singleton]
      exact hlen ▸ idxOf_lt_length hev
    by_cases h2lt : c.2 < d.2
    · have hmidS : (c.1, d.2) ∈ S := hD d hdS (c.1, d.2) h1 le_rfl
      have hlbl := hv.2.2.1 c.1 c.2 d.2 (by simpa using hc_mem) hmidS h2lt
      simp only [label] at hlbl
      have hbound := hlt_len (c.1, d.2) hmidS
      rw [hidx_c] at hlbl
      omega
    · have hc2eq : c.2 = d.2 := le_antisymm h2 (not_lt.mp h2lt)
      have h1lt : c.1 < d.1 := by
        refine lt_of_le_of_ne h1 ?_
        intro heq
        apply hdc
        ext <;> [exact heq.symm; exact hc2eq.symm]
      have hdeq : (d.1, c.2) = d := Prod.ext rfl hc2eq
      have hlbl := hv.2.2.2 c.1 c.2 d.1 (by simpa using hc_mem)
        (by simpa [hc2eq] using hdS) h1lt
      simp only [label] at hlbl
      have hbound := hlt_len d hdS
      rw [hidx_c, hdeq] at hlbl
      omega
  have hu_mem : ∀ x, x ∈ u ↔ x ∈ S.erase c := by
    intro x
    rw [Finset.mem_erase, ← hmem_v x, ← hv_eq, List.mem_append, List.mem_singleton]
    constructor
    · intro hxu
      refine ⟨fun hxc => hc_not_u (hxc ▸ hxu), Or.inl hxu⟩
    · rintro ⟨hxc, hxu | rfl⟩
      · exact hxu
      · exact absurd rfl hxc
  have hu_std : StandardTableau (S.erase c) u := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext x
      rw [List.mem_toFinset, hu_mem x]
    · exact (List.nodup_append.mp hnodup).1
    · intro i j k hij hik hjk
      have hij_u := (hu_mem _).mpr hij
      have hik_u := (hu_mem _).mpr hik
      have hlbl := hv.2.2.1 i j k (Finset.erase_subset c S hij) (Finset.erase_subset c S hik) hjk
      simpa only [label, ← hv_eq, idxOf_append_left hij_u, idxOf_append_left hik_u] using hlbl
    · intro i j k hij hkj hik
      have hij_u := (hu_mem _).mpr hij
      have hkj_u := (hu_mem _).mpr hkj
      have hlbl := hv.2.2.2 i j k (Finset.erase_subset c S hij) (Finset.erase_subset c S hkj) hik
      simpa only [label, ← hv_eq, idxOf_append_left hij_u, idxOf_append_left hkj_u] using hlbl
  exact ⟨u, c, hv_eq.symm, hc_corner, hu_std⟩

private lemma mapIdx_append_singleton (u : List Box) (c : Box) (f : ℕ → Box → ℤ) :
    (u ++ [c]).mapIdx f = u.mapIdx f ++ [f u.length c] := by
  rw [List.mapIdx_append]
  change u.mapIdx f ++ [f (0 + u.length) c] = u.mapIdx f ++ [f u.length c]
  simp

private lemma score_append_singleton (w : ℕ → ℤ) (u : List Box) (c : Box) :
    score w (u ++ [c]) = score w u + w (u.length + 1) * content c := by
  simp only [score, mapIdx_append_singleton, List.sum_append, List.sum_cons, List.sum_nil,
    add_zero]

private lemma planAux_spec (w : ℕ → ℤ) :
    ∀ (h : ℕ) (S : Shape), Diagram S → S.card = h →
      StandardTableau S (planAux w h S) ∧
        ∀ v, StandardTableau S v → score w v ≤ score w (planAux w h S)
  | 0, S, _, hcard => by
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    dsimp only [planAux]
    refine ⟨⟨by simp, List.nodup_nil, fun _ _ _ h => by simp at h,
      fun _ _ _ h => by simp at h⟩, fun v hv => ?_⟩
    have hv_nil : v = [] := by
      have hv0 : v.length = 0 := standardTableau_length hv
      exact List.length_eq_zero_iff.mp hv0
    subst hv_nil
    exact le_rfl
  | h + 1, S, hD, hcard => by
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    have hcl_ne : cornerList S ≠ [] := cornerList_ne_nil hS
    let options := (cornerList S).map fun c => planAux w h (S.erase c) ++ [c]
    have hopt_ne : options ≠ [] := by
      simp [options, hcl_ne]
    let arg := @List.argmax (List Box) ℤ Int.instLinearOrder.toPreorder Int.decLt (score w) options
    have harg_ne : arg ≠ none := by
      rw [ne_eq, List.argmax_eq_none]
      exact hopt_ne
    obtain ⟨m, hm_eq⟩ := Option.ne_none_iff_exists'.mp harg_ne
    have hplan_eq : planAux w (h + 1) S = m := by
      change arg.getD [] = m
      rw [hm_eq]
      rfl
    have hm_mem : m ∈ options := List.argmax_mem hm_eq
    obtain ⟨c0, hc0_list, hc0_eq⟩ := List.mem_map.mp hm_mem
    have hc0 : corner S c0 := mem_cornerList_iff.mp hc0_list
    have hD0 : Diagram (S.erase c0) := diagram_erase_of_corner hD hc0
    have hcard0 : (S.erase c0).card = h := by
      rw [Finset.card_erase_of_mem hc0.1, hcard]
      omega
    have ih0 := planAux_spec w h (S.erase c0) hD0 hcard0
    have hm_std : StandardTableau S m := by
      rw [← hc0_eq]
      exact standardTableau_append_corner hc0 ih0.1
    refine ⟨hplan_eq ▸ hm_std, fun v hv => ?_⟩
    rw [hplan_eq]
    obtain ⟨u, c, hv_eq, hc, hu_std⟩ := standardTableau_dropLast_corner hD hS hv
    have hDc : Diagram (S.erase c) := diagram_erase_of_corner hD hc
    have hcardc : (S.erase c).card = h := by
      rw [Finset.card_erase_of_mem hc.1, hcard]
      omega
    have ihc := planAux_spec w h (S.erase c) hDc hcardc
    have hu_len : u.length = h := (standardTableau_length hu_std).trans hcardc
    have hnext_len : (planAux w h (S.erase c)).length = h :=
      (standardTableau_length ihc.1).trans hcardc
    have hopt_c : planAux w h (S.erase c) ++ [c] ∈ options :=
      List.mem_map.mpr ⟨c, mem_cornerList_iff.mpr hc, rfl⟩
    have hbest : score w (planAux w h (S.erase c) ++ [c]) ≤ score w m :=
      List.le_of_mem_argmax hopt_c hm_eq
    have hprev_le : score w u ≤ score w (planAux w h (S.erase c)) := ihc.2 u hu_std
    calc
      score w v
        = score w (u ++ [c]) := by rw [hv_eq]
      _ = score w u + w (u.length + 1) * content c := score_append_singleton w u c
      _ ≤ score w (planAux w h (S.erase c)) + w (h + 1) * content c := by
          rw [hu_len]
          omega
      _ = score w (planAux w h (S.erase c) ++ [c]) := by
          rw [score_append_singleton, hnext_len]
      _ ≤ score w m := hbest

end Combinatorics

section Eigenvalues

private lemma sum_mapIdx_fin :
    ∀ {m : ℕ} (u : List Box) (_hu : u.length = m) (g : ℕ → Box → ℤ),
      (u.mapIdx g).sum = ∑ i : Fin m, g i.val ((u[i.val]?).getD (0, 0))
  | 0, u, hu, g => by
    have hu0 : u = [] := List.length_eq_zero_iff.mp hu
    subst hu0
    simp
  | k + 1, u, hu, g => by
    have hu_ne : u ≠ [] := List.ne_nil_of_length_eq_add_one hu
    let u' := u.dropLast
    let c := u.getLast hu_ne
    have hu_eq : u' ++ [c] = u := List.dropLast_append_getLast hu_ne
    have hu'_len : u'.length = k := by
      have hlen : u'.length + 1 = u.length := by
        rw [← hu_eq, List.length_append, List.length_singleton]
      omega
    have ih := sum_mapIdx_fin u' hu'_len g
    rw [← hu_eq, mapIdx_append_singleton, List.sum_append, List.sum_cons, List.sum_nil,
      add_zero, hu'_len, ih, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hi : i.val < u'.length := hu'_len ▸ i.isLt
      simp [List.getElem?_append_left hi]
    · simp [hu'_len]

private lemma score_selectedWeight_eq {n : ℕ} (A : Finset (Fin n))
    {u : List Box} (hu : u.length = n) :
    score (selectedWeight A) u = ∑ j ∈ A, labelContent u j := by
  unfold score
  rw [sum_mapIdx_fin u hu]
  have hterm : ∀ j : Fin n,
      selectedWeight A (j.val + 1) * content ((u[j.val]?).getD (0, 0)) =
        if j ∈ A then labelContent u j else 0 := by
    intro j
    have hmem : j.val + 1 ∈ A.image (fun x : Fin n => x.val + 1) ↔ j ∈ A := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hxA, hxeq⟩
        have hx : x = j := Fin.ext (Nat.succ.inj hxeq)
        exact hx ▸ hxA
      · intro hjA
        exact ⟨j, hjA, rfl⟩
    simp only [selectedWeight, labelContent, hmem]
    split_ifs <;> simp
  simp_rw [hterm]
  simp [Finset.sum_ite_mem, Finset.univ_inter]

private lemma selectedAction_apply {n : ℕ} {T : Type*}
    (ρ : Equiv.Perm (Fin n) →* Module.End ℂ (T → ℂ)) (A : Finset (Fin n))
    (c : T → Fin n → ℤ) (hY : YoungContentRule ρ c)
    (v : T → ℂ) (t : T) :
    selectedAction ρ A v t = (∑ j ∈ A, (c t j : ℂ)) * v t := by
  simp only [selectedAction, LinearMap.sum_apply, Finset.sum_apply]
  have hterm : ∀ j ∈ A, jucys ρ j v t = (c t j : ℂ) * v t := fun j _ => hY j v t
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]

end Eigenvalues

lemma main_aux :
    ∀ (S : Shape), Diagram S → ∀ A : Finset (Fin S.card),
      let w := selectedWeight A
      let l := plan w S
      StandardTableau S l ∧ (∀ v, StandardTableau S v → score w v ≤ score w l) ∧
      ∀ ρ : Equiv.Perm (Fin S.card) →* Module.End ℂ ({v : List Box // StandardTableau S v} → ℂ),
        YoungContentRule ρ (fun t j => labelContent t.val j) →
        (selectedAction ρ A).HasEigenvalue ((score w l : ℤ) : ℂ) ∧
        ∀ z : ℂ, (selectedAction ρ A).HasEigenvalue z →
          z.im = 0 ∧ z.re ≤ (score w l : ℝ) := by
  intro S hD A
  dsimp only
  let w := selectedWeight A
  let l := plan w S
  have hplan := planAux_spec w S.card S hD rfl
  have hl_std : StandardTableau S l := hplan.1
  have hl_opt : ∀ v, StandardTableau S v → score w v ≤ score w l := hplan.2
  refine ⟨hl_std, hl_opt, fun ρ hY => ⟨?_, ?_⟩⟩
  · let T := {v : List Box // StandardTableau S v}
    let t₀ : T := ⟨l, hl_std⟩
    let v₀ : T → ℂ := fun t => if t = t₀ then 1 else 0
    have hv₀_ne : v₀ ≠ 0 := by
      intro hzero
      have h1 : v₀ t₀ = 0 := congr_fun hzero t₀
      simp [v₀] at h1
    have hv₀_eig : selectedAction ρ A v₀ = ((score w l : ℤ) : ℂ) • v₀ := by
      ext t
      rw [selectedAction_apply ρ A _ hY v₀ t, Pi.smul_apply, smul_eq_mul]
      by_cases htt₀ : t = t₀
      · subst htt₀
        have hsum := score_selectedWeight_eq A (standardTableau_length hl_std)
        have hsumC : (∑ j ∈ A, (labelContent l j : ℂ)) = ((score w l : ℤ) : ℂ) := by
          norm_cast
          exact hsum.symm
        simp only [t₀]
        rw [hsumC]
      · simp [v₀, htt₀]
    change (selectedAction ρ A).eigenspace ((score w l : ℤ) : ℂ) ≠ ⊥
    rw [Submodule.ne_bot_iff]
    exact ⟨v₀, Module.End.mem_eigenspace_iff.mpr hv₀_eig, hv₀_ne⟩
  · intro z hz
    change (selectedAction ρ A).eigenspace z ≠ ⊥ at hz
    rw [Submodule.ne_bot_iff] at hz
    obtain ⟨v, hv_mem, hv_ne⟩ := hz
    have hv_eig : selectedAction ρ A v = z • v := Module.End.mem_eigenspace_iff.mp hv_mem
    obtain ⟨t, hvt⟩ := Function.ne_iff.mp hv_ne
    have hev_t := congr_fun hv_eig t
    rw [selectedAction_apply ρ A _ hY v t, Pi.smul_apply, smul_eq_mul] at hev_t
    have hsum := score_selectedWeight_eq A (standardTableau_length t.2)
    have hsumC : (∑ j ∈ A, (labelContent t.val j : ℂ)) = ((score w t.val : ℤ) : ℂ) := by
      norm_cast
      exact hsum.symm
    rw [hsumC] at hev_t
    have hz_eq : z = ((score w t.val : ℤ) : ℂ) := (mul_right_cancel₀ hvt hev_t).symm
    rw [hz_eq]
    refine ⟨Complex.intCast_im _, ?_⟩
    simpa only [Complex.intCast_re] using (Int.cast_le (R := ℝ)).mpr (hl_opt t.val t.2)

end OMA.P_mo_93164

theorem OMA.solution : type_of% @OMA.S_mo_93164.main :=
  OMA.P_mo_93164.main_aux

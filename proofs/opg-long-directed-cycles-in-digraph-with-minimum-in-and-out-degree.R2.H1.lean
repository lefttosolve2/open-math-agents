import OMAReductions.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R2

-- Step opg-long-directed-cycles-in-digraph-with-minimum-in-and-out-degree.R2.H1: hypothesis H1 of reduction opg-long-directed-cycles-in-digraph-with-minimum-in-and-out-degree.R2
-- Credit: @mafo5000
-- H1 := ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],     3 ≤ Fintype.card V → IsOriented G → IsStrong G →     (∀ u v, u ≠ v → G.Adj u v ∨ G.Adj v u) →     HasDirectedCycleOfLength G (Fintype.card V)

namespace OMA.CamionProof

open OMA.S_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree

lemma exists_edge_crossing {V : Type} (G : Digraph V) (P : V → Prop) {u v : V}
    (huv : Relation.ReflTransGen G.Adj u v) (hu : P u) (hv : ¬ P v) :
    ∃ x y, P x ∧ ¬ P y ∧ G.Adj x y := by
  revert hv
  induction huv with
  | refl =>
    intro hv
    exact (hv hu).elim
  | @tail w z _ hstep ih =>
    intro hz
    by_cases hw : P w
    · exact ⟨w, z, hw, hz, hstep⟩
    · exact ih hw

lemma adj_ne_of_oriented {V : Type} {G : Digraph V} (hor : IsOriented G) {u v : V}
    (h : G.Adj u v) : u ≠ v := by
  rintro rfl
  exact hor _ _ h h

lemma val_finRotate_eq {k : ℕ} (hk : 0 < k) (t : Fin k) :
    (finRotate k t : ℕ) = if t.val + 1 = k then 0 else t.val + 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [coe_finRotate]
  by_cases h : t = Fin.last n
  · subst h
    simp
  · have hlt : t.val < n := Fin.val_lt_last h
    have hne : t.val ≠ n := hlt.ne
    simp [h, hne]

lemma exists_three_cycle {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    (hcard : 3 ≤ Fintype.card V) (hor : IsOriented G) (hstrong : IsStrong G)
    (htourn : ∀ u v, u ≠ v → G.Adj u v ∨ G.Adj v u) :
    HasDirectedCycleOfLength G 3 := by
  let v₀ : V := Classical.arbitrary V
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hu⟩ := exists_ne v₀
  obtain ⟨x, a, hx, _, hxa⟩ :=
    exists_edge_crossing G (fun w => w = v₀) (hstrong v₀ u) rfl hu
  subst hx
  obtain ⟨y, z, hy, hz_not, hyz⟩ :=
    exists_edge_crossing G (fun w => G.Adj v₀ w) (hstrong a v₀) hxa (fun h => hor _ _ h h)
  have hzv_ne : z ≠ v₀ := by
    rintro rfl
    exact hor _ _ hy hyz
  have hzv : G.Adj z v₀ := by
    rcases htourn v₀ z (Ne.symm hzv_ne) with h | h
    · exact (hz_not h).elim
    · exact h
  refine ⟨![v₀, y, z], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact absurd (hij ▸ hy) (fun h => hor _ _ h h)
    · exact absurd (hij ▸ hzv) (fun h => hor _ _ h h)
    · exact absurd (hij ▸ hy) (fun h => hor _ _ h h)
    · exact absurd (hij ▸ hyz) (fun h => hor _ _ h h)
    · exact absurd (hij ▸ hzv) (fun h => hor _ _ h h)
    · exact absurd (hij ▸ hyz) (fun h => hor _ _ h h)
  · intro i
    fin_cases i
    · simpa using hy
    · simpa using hyz
    · simpa using hzv

lemma exists_finRotate_step {k : ℕ} (hk : 0 < k) (P : Fin k → Prop)
    {i j : Fin k} (hi : P i) (hj : ¬ P j) :
    ∃ m : Fin k, P m ∧ ¬ P (finRotate k m) := by
  by_contra hall
  push Not at hall
  let step : ℕ → Fin k := fun t => ⟨(i.val + t) % k, Nat.mod_lt _ hk⟩
  have hstep_rot : ∀ t : ℕ, finRotate k (step t) = step (t + 1) := by
    intro t
    ext
    rw [val_finRotate_eq hk]
    dsimp [step]
    have hlt : (i.val + t) % k < k := Nat.mod_lt _ hk
    have hmod : (i.val + (t + 1)) % k = ((i.val + t) % k + 1) % k := by
      rw [← Nat.add_assoc]
      simp [Nat.add_mod]
    rw [hmod]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega : (i.val + t) % k + 1 < k)]
  have hwalk : ∀ t : ℕ, P (step t) := by
    intro t
    induction t with
    | zero =>
      have h0 : step 0 = i := by
        ext
        dsimp [step]
        simp [Nat.mod_eq_of_lt i.isLt]
      rwa [h0]
    | succ t ih =>
      have hnext := hall (step t) ih
      rwa [hstep_rot t] at hnext
  have hreach := hwalk (k + j.val - i.val)
  have hj_eq : step (k + j.val - i.val) = j := by
    ext
    dsimp [step]
    have hi_lt : i.val < k := i.isLt
    rw [show i.val + (k + j.val - i.val) = k + j.val by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
  rw [hj_eq] at hreach
  exact hj hreach

lemma extend_cycle_case_a {V : Type} {G : Digraph V} {k : ℕ} (hk : 3 ≤ k)
    (hor : IsOriented G) (htourn : ∀ u v, u ≠ v → G.Adj u v ∨ G.Adj v u)
    {c : Fin k → V} (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin k, G.Adj (c i) (c (finRotate k i)))
    {x : V} (hx_not : ∀ i : Fin k, x ≠ c i)
    {i j : Fin k} (hi : G.Adj (c i) x) (hj : G.Adj x (c j)) :
    HasDirectedCycleOfLength G (k + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hk0 : 0 < n + 1 := Nat.succ_pos n
  obtain ⟨m, hm1, hm2_not⟩ :=
    exists_finRotate_step hk0 (fun t => G.Adj (c t) x) hi (fun h => hor _ _ hj h)
  have hm2 : G.Adj x (c (finRotate (n + 1) m)) := by
    rcases htourn x (c (finRotate (n + 1) m)) (hx_not _) with h | h
    · exact h
    · exact (hm2_not h).elim
  let c' : Fin (n + 1) → V := fun t => c (t + (m + 1))
  have hc'_inj : Function.Injective c' :=
    hc_inj.comp (add_left_injective (m + 1))
  have hc'_adj : ∀ t : Fin (n + 1), G.Adj (c' t) (c' (finRotate (n + 1) t)) := by
    intro t
    dsimp [c']
    rw [finRotate_apply]
    have hrot : t + 1 + (m + 1) = finRotate (n + 1) (t + (m + 1)) := by
      rw [finRotate_apply]
      abel
    rw [hrot]
    exact hc_adj (t + (m + 1))
  have hc'_last : c' ⟨n, by omega⟩ = c m := by
    dsimp [c']
    congr 1
    have hlast : (⟨n, by omega⟩ : Fin (n + 1)) + 1 = 0 := by
      ext
      simp [Fin.add_def, Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
    calc
      (⟨n, by omega⟩ : Fin (n + 1)) + (m + 1)
          = ((⟨n, by omega⟩ : Fin (n + 1)) + 1) + m := by abel
      _ = 0 + m := by rw [hlast]
      _ = m := zero_add m
  have hc'_zero : c' 0 = c (finRotate (n + 1) m) := by
    dsimp [c']
    rw [zero_add, finRotate_apply]
  let c'' : Fin (n + 2) → V := fun t =>
    if h : t.val < n + 1 then c' ⟨t.val, h⟩ else x
  refine ⟨c'', ?_, ?_⟩
  · intro a b hab
    dsimp [c''] at hab
    split_ifs at hab with ha hb hb
    · have := hc'_inj hab
      exact Fin.ext (Fin.mk.inj this)
    · exact (hx_not _ hab.symm).elim
    · exact (hx_not _ hab).elim
    · exact Fin.ext (by omega)
  · intro t
    dsimp [c'']
    by_cases ht1 : t.val + 1 < n + 1
    · have ht : t.val < n + 1 := by omega
      have hrot_val : (finRotate (n + 2) t).val = t.val + 1 := by
        rw [val_finRotate_eq (by omega)]
        split_ifs <;> omega
      have hrot_lt : (finRotate (n + 2) t).val < n + 1 := by omega
      rw [dif_pos ht, dif_pos hrot_lt]
      have hsub : (⟨(finRotate (n + 2) t).val, hrot_lt⟩ : Fin (n + 1)) =
          finRotate (n + 1) ⟨t.val, ht⟩ := by
        ext
        dsimp only
        rw [hrot_val, val_finRotate_eq hk0]
        dsimp only
        split_ifs <;> omega
      rw [hsub]
      exact hc'_adj ⟨t.val, ht⟩
    · by_cases ht2 : t.val + 1 = n + 1
      · have ht : t.val < n + 1 := by omega
        have hrot_val : (finRotate (n + 2) t).val = n + 1 := by
          rw [val_finRotate_eq (by omega)]
          split_ifs <;> omega
        have hrot_nlt : ¬ (finRotate (n + 2) t).val < n + 1 := by omega
        rw [dif_pos ht, dif_neg hrot_nlt]
        have hlast_eq : (⟨t.val, ht⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := by
          ext
          dsimp only
          omega
        rw [hlast_eq, hc'_last]
        exact hm1
      · have ht_eq : t.val = n + 1 := by omega
        have ht_nlt : ¬ t.val < n + 1 := by omega
        have hrot_val : (finRotate (n + 2) t).val = 0 := by
          rw [val_finRotate_eq (by omega)]
          split_ifs <;> omega
        have hrot_lt : (finRotate (n + 2) t).val < n + 1 := by omega
        rw [dif_neg ht_nlt, dif_pos hrot_lt]
        have hzero_eq : (⟨(finRotate (n + 2) t).val, hrot_lt⟩ : Fin (n + 1)) = 0 := by
          ext
          simp only [Fin.val_zero, hrot_val]
        rw [hzero_eq, hc'_zero]
        exact hm2

lemma extend_cycle_case_b {V : Type} {G : Digraph V} {k : ℕ} (hk : 3 ≤ k)
    (hor : IsOriented G)
    {c : Fin k → V} (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin k, G.Adj (c i) (c (finRotate k i)))
    {y z : V} (hy : ∀ i : Fin k, G.Adj (c i) y) (hz : ∀ i : Fin k, G.Adj z (c i))
    (hyz : G.Adj y z) :
    HasDirectedCycleOfLength G (k + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hk0 : 0 < n + 1 := Nat.succ_pos n
  have hy_not : ∀ i : Fin (n + 1), y ≠ c i := by
    intro i h
    exact hor _ _ (hy i) (h ▸ hy i)
  have hz_not : ∀ i : Fin (n + 1), z ≠ c i := by
    intro i h
    exact hor _ _ (hz i) (h ▸ hz i)
  have hyz_ne : y ≠ z := adj_ne_of_oriented hor hyz
  let c'' : Fin (n + 2) → V := fun t =>
    if t.val = 0 then c 0
    else if t.val = 1 then y
    else if t.val = 2 then z
    else c ⟨t.val - 1, by omega⟩
  refine ⟨c'', ?_, ?_⟩
  · intro a b hab
    dsimp [c''] at hab
    split_ifs at hab with ha0 ha1 ha2 hb0 hb1 hb2
    · exact Fin.ext (by omega)
    · exact (hy_not _ hab.symm).elim
    · exact (hz_not _ hab.symm).elim
    · have := hc_inj hab
      have h0 : (0 : ℕ) = b.val - 1 := by
        simpa using congrArg Fin.val this
      omega
    · exact (hy_not _ hab).elim
    · exact Fin.ext (by omega)
    · exact (hyz_ne hab).elim
    · exact (hy_not _ hab).elim
    · exact (hz_not _ hab).elim
    · exact (hyz_ne hab.symm).elim
    · exact Fin.ext (by omega)
    · exact (hz_not _ hab).elim
    · have := hc_inj hab
      have h0 : a.val - 1 = 0 := by
        simpa using congrArg Fin.val this
      omega
    · exact (hy_not _ hab.symm).elim
    · exact (hz_not _ hab.symm).elim
    · have := hc_inj hab
      have heq : a.val - 1 = b.val - 1 := Fin.mk.inj this
      exact Fin.ext (by omega)
  · intro t
    dsimp [c'']
    have hrot_val := val_finRotate_eq (by omega : 0 < n + 2) t
    by_cases ht0 : t.val = 0
    · have hrot1 : (finRotate (n + 2) t).val = 1 := by
        rw [hrot_val]; split_ifs <;> omega
      rw [if_pos ht0, if_neg (by omega : (finRotate (n + 2) t).val ≠ 0), if_pos hrot1]
      exact hy 0
    · by_cases ht1 : t.val = 1
      · have hrot2 : (finRotate (n + 2) t).val = 2 := by
          rw [hrot_val]; split_ifs <;> omega
        rw [if_neg ht0, if_pos ht1,
          if_neg (by omega : (finRotate (n + 2) t).val ≠ 0),
          if_neg (by omega : (finRotate (n + 2) t).val ≠ 1),
          if_pos hrot2]
        exact hyz
      · by_cases ht2 : t.val = 2
        · have hrot3 : (finRotate (n + 2) t).val = 3 := by
            rw [hrot_val]; split_ifs <;> omega
          rw [if_neg ht0, if_neg ht1, if_pos ht2,
            if_neg (by omega : (finRotate (n + 2) t).val ≠ 0),
            if_neg (by omega : (finRotate (n + 2) t).val ≠ 1),
            if_neg (by omega : (finRotate (n + 2) t).val ≠ 2)]
          exact hz ⟨(finRotate (n + 2) t).val - 1, by omega⟩
        · by_cases htk : t.val < n + 1
          · have hrot_succ : (finRotate (n + 2) t).val = t.val + 1 := by
              rw [hrot_val]; split_ifs <;> omega
            rw [if_neg ht0, if_neg ht1, if_neg ht2,
              if_neg (by omega : (finRotate (n + 2) t).val ≠ 0),
              if_neg (by omega : (finRotate (n + 2) t).val ≠ 1),
              if_neg (by omega : (finRotate (n + 2) t).val ≠ 2)]
            have hstep : (⟨(finRotate (n + 2) t).val - 1, by omega⟩ : Fin (n + 1)) =
                finRotate (n + 1) ⟨t.val - 1, by omega⟩ := by
              ext
              dsimp only
              rw [hrot_succ, val_finRotate_eq hk0]
              dsimp only
              split_ifs <;> omega
            have hgoal := hc_adj ⟨t.val - 1, by omega⟩
            rwa [← hstep] at hgoal
          · have hteq : t.val = n + 1 := by omega
            have hrot0 : (finRotate (n + 2) t).val = 0 := by
              rw [hrot_val]; split_ifs <;> omega
            rw [if_neg ht0, if_neg ht1, if_neg ht2, if_pos hrot0]
            have hstep : (0 : Fin (n + 1)) = finRotate (n + 1) ⟨t.val - 1, by omega⟩ := by
              ext
              rw [val_finRotate_eq hk0]
              simp only [Fin.val_zero]
              split_ifs <;> omega
            have hgoal := hc_adj ⟨t.val - 1, by omega⟩
            rwa [← hstep] at hgoal

lemma extend_cycle {V : Type} [Fintype V] (G : Digraph V) {k : ℕ}
    (hk : 3 ≤ k) (hklt : k < Fintype.card V)
    (hor : IsOriented G) (hstrong : IsStrong G)
    (htourn : ∀ u v, u ≠ v → G.Adj u v ∨ G.Adj v u)
    (hc : HasDirectedCycleOfLength G k) :
    HasDirectedCycleOfLength G (k + 1) := by
  obtain ⟨c, hc_inj, hc_adj⟩ := hc
  by_cases hA : ∃ x : V, (∀ i : Fin k, x ≠ c i) ∧ (∃ i, G.Adj (c i) x) ∧ (∃ j, G.Adj x (c j))
  · obtain ⟨x, hx_not, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hA
    exact extend_cycle_case_a hk hor htourn hc_inj hc_adj hx_not hi hj
  · have hOI : ∀ x : V, (∀ i : Fin k, x ≠ c i) →
        (∀ i : Fin k, G.Adj (c i) x) ∨ (∀ i : Fin k, G.Adj x (c i)) := by
      intro x hx_not
      by_cases hfrom : ∃ i, G.Adj (c i) x
      · left
        have hnot_to : ¬ ∃ j, G.Adj x (c j) := fun hto => hA ⟨x, hx_not, hfrom, hto⟩
        intro j
        rcases htourn (c j) x (hx_not j).symm with h | h
        · exact h
        · exact (hnot_to ⟨j, h⟩).elim
      · right
        intro i
        rcases htourn x (c i) (hx_not i) with h | h
        · exact h
        · exact (hfrom ⟨i, h⟩).elim
    have hex : ∃ x₀ : V, ∀ i : Fin k, x₀ ≠ c i := by
      by_contra h
      push Not at h
      have hsurj : Function.Surjective c := fun x =>
        let ⟨i, hi⟩ := h x
        ⟨i, hi.symm⟩
      have hle := Fintype.card_le_of_surjective c hsurj
      simp only [Fintype.card_fin] at hle
      omega
    obtain ⟨x₀, hx₀⟩ := hex
    have hk0 : 0 < k := by omega
    obtain ⟨u, y₀, huS, hy₀_notS, huy₀⟩ :=
      exists_edge_crossing G (fun w => ∃ i : Fin k, w = c i)
        (hstrong (c ⟨0, hk0⟩) x₀) ⟨⟨0, hk0⟩, rfl⟩
        (fun ⟨i, hi⟩ => hx₀ i hi)
    have hy₀_not : ∀ i : Fin k, y₀ ≠ c i := fun i hi => hy₀_notS ⟨i, hi⟩
    have hy₀ : ∀ i : Fin k, G.Adj (c i) y₀ := by
      rcases hOI y₀ hy₀_not with h | h
      · exact h
      · obtain ⟨i₀, rfl⟩ := huS
        exact (hor _ _ huy₀ (h i₀)).elim
    let O : V → Prop := fun w => ∀ i : Fin k, G.Adj (c i) w
    have hc0_notO : ¬ O (c ⟨0, hk0⟩) := fun h => hor _ _ (h ⟨0, hk0⟩) (h ⟨0, hk0⟩)
    obtain ⟨y, z, hyO, hz_notO, hyz⟩ :=
      exists_edge_crossing G O (hstrong y₀ (c ⟨0, hk0⟩)) hy₀ hc0_notO
    have hz_not : ∀ i : Fin k, z ≠ c i := by
      intro i hzi
      subst hzi
      exact hor _ _ hyz (hyO i)
    have hzI : ∀ i : Fin k, G.Adj z (c i) := by
      rcases hOI z hz_not with h | h
      · exact (hz_notO h).elim
      · exact h
    exact extend_cycle_case_b hk hor hc_inj hc_adj hyO hzI hyz

end OMA.CamionProof

theorem OMA.solution : OMA.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R2.H1 := by
  intro V _ _ G _ hcard hor hstrong htourn
  have hstep : ∀ m : ℕ, 3 + m ≤ Fintype.card V →
      OMA.S_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree.HasDirectedCycleOfLength G (3 + m) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact OMA.CamionProof.exists_three_cycle G hcard hor hstrong htourn
    | succ m ih =>
      intro hm
      have h1 : 3 ≤ 3 + m := by omega
      have h2 : 3 + m < Fintype.card V := by
        have : 3 + (m + 1) = (3 + m) + 1 := by omega
        omega
      have h3 : 3 + m ≤ Fintype.card V := by omega
      rw [show 3 + (m + 1) = (3 + m) + 1 by omega]
      exact OMA.CamionProof.extend_cycle G h1 h2 hor hstrong htourn (ih h3)
  have hres := hstep (Fintype.card V - 3) (by omega)
  rwa [show 3 + (Fintype.card V - 3) = Fintype.card V by omega] at hres

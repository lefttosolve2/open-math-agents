import OMAReductions.R_opg_saturated_k_sperner_systems_of_minimum_size_R1

open OMA.S_opg_saturated_k_sperner_systems_of_minimum_size

private def HasChainBelow {n : ℕ} (𝓕 : Finset (Finset (Fin n))) (r : ℕ) (A : Finset (Fin n)) : Prop :=
  ∃ c : Fin (r + 1) → Finset (Fin n), StrictMono c ∧ (∀ i, c i ∈ 𝓕) ∧ c ⟨r, Nat.lt_succ_self r⟩ = A

private def HasChainAbove {n : ℕ} (𝓕 : Finset (Finset (Fin n))) (s : ℕ) (A : Finset (Fin n)) : Prop :=
  ∃ d : Fin (s + 1) → Finset (Fin n), StrictMono d ∧ (∀ i, d i ∈ 𝓕) ∧ d ⟨0, Nat.succ_pos s⟩ = A

private lemma card_ge_of_strictMono {n m : ℕ} (c : Fin (m + 1) → Finset (Fin n)) (hc : StrictMono c) :
    ∀ i : Fin (m + 1), i.val ≤ (c i).card := by
  intro ⟨v, hv⟩
  induction v with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk : k < m + 1 := Nat.lt_trans (Nat.lt_succ_self k) hv
    have hlt : c ⟨k, hk⟩ ⊂ c ⟨k + 1, hv⟩ := hc (show (⟨k, hk⟩ : Fin (m + 1)) < ⟨k + 1, hv⟩ from Nat.lt_succ_self k)
    have hcard : (c ⟨k, hk⟩).card < (c ⟨k + 1, hv⟩).card := Finset.card_lt_card hlt
    have hih := ih hk
    dsimp only at hih ⊢
    omega

private lemma card_add_le_of_strictMono {n m : ℕ} (d : Fin (m + 1) → Finset (Fin n)) (hd : StrictMono d) :
    ∀ i : Fin (m + 1), (d ⟨0, Nat.succ_pos m⟩).card + i.val ≤ (d i).card := by
  intro ⟨v, hv⟩
  induction v with
  | zero => simp
  | succ k ih =>
    have hk : k < m + 1 := Nat.lt_trans (Nat.lt_succ_self k) hv
    have hlt : d ⟨k, hk⟩ ⊂ d ⟨k + 1, hv⟩ := hd (show (⟨k, hk⟩ : Fin (m + 1)) < ⟨k + 1, hv⟩ from Nat.lt_succ_self k)
    have hcard : (d ⟨k, hk⟩).card < (d ⟨k + 1, hv⟩).card := Finset.card_lt_card hlt
    have hih := ih hk
    dsimp only at hih ⊢
    omega

theorem OMA.solution : OMA.R_opg_saturated_k_sperner_systems_of_minimum_size_R1.H1 := by
  classical
  intro k n hk 𝓕 hF hcard
  -- Step 1: Pigeonhole gives u ≠ v not separated by 𝓕
  let sig : Fin n → Finset (Finset (Fin n)) := fun x => 𝓕.filter (fun A => x ∈ A)
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin n)), sig x ∈ 𝓕.powerset := fun x _ =>
    Finset.mem_powerset.2 (Finset.filter_subset _ _)
  have hlt_card : 𝓕.powerset.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
    exact hcard
  obtain ⟨u, _, v, _, huv_ne, huv_sig⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card hmaps
  have huv : ∀ A ∈ 𝓕, u ∈ A ↔ v ∈ A := by
    intro A hA
    have h1 : A ∈ sig u ↔ A ∈ sig v := by rw [huv_sig]
    simpa [sig, hA] using h1

  -- Step 2: Middle layer L with r below and s = k - 1 - r above
  let r : ℕ := (k - 1) / 2
  let s : ℕ := k - 1 - r
  have hrs : r + s = k - 1 := by omega
  have hr_le_s : r ≤ s := by omega
  let L : Finset (Finset (Fin n)) := 𝓕.filter (fun A => HasChainBelow 𝓕 r A ∧ HasChainAbove 𝓕 s A)
  let 𝓟 : Finset (Finset (Fin n)) := L.filter (fun A => u ∉ A)
  let 𝓠 : Finset (Finset (Fin n)) := (L.filter (fun A => u ∈ A)).image (fun A => Aᶜ)
  refine ⟨𝓟, 𝓠, ?_, ?_, ?_, ?_, ?_⟩
  · -- Cardinality: |𝓟| + |𝓠| ≤ |L| ≤ |𝓕|
    have hQ : 𝓠.card ≤ (L.filter (fun A => u ∈ A)).card := Finset.card_image_le
    have hpart : (L.filter (fun A => u ∉ A)).card + (L.filter (fun A => u ∈ A)).card = L.card := by
      have hdisj : Disjoint (L.filter (fun A => u ∉ A)) (L.filter (fun A => u ∈ A)) := by
        rw [Finset.disjoint_left]; intro A h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion : L.filter (fun A => u ∉ A) ∪ L.filter (fun A => u ∈ A) = L := by
        ext A; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hL : L.card ≤ 𝓕.card := Finset.card_le_card (Finset.filter_subset _ _)
    dsimp only [𝓟]
    omega
  · -- Cross-intersecting: P ∈ 𝓟, Q = Aᶜ ∈ 𝓠 → (P ∩ Q).Nonempty
    intro P hP Q hQ
    rw [Finset.mem_filter] at hP
    obtain ⟨hPL, huP⟩ := hP
    rw [Finset.mem_image] at hQ
    obtain ⟨A, hA_filt, rfl⟩ := hQ
    rw [Finset.mem_filter] at hA_filt
    obtain ⟨hAL, huA⟩ := hA_filt
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hPsubA : P ⊆ A := by
      intro x hx
      by_contra hxA
      have hx_inter : x ∈ P ∩ Aᶜ := Finset.mem_inter.2 ⟨hx, Finset.mem_compl.2 hxA⟩
      rw [hemp] at hx_inter
      exact Finset.notMem_empty x hx_inter
    have hPneA : P ≠ A := fun heq => huP (heq ▸ huA)
    have hPssA : P ⊂ A := ssubset_iff_subset_ne.2 ⟨hPsubA, hPneA⟩
    rw [Finset.mem_filter] at hPL hAL
    obtain ⟨_, ⟨c, hc_mono, hc_mem, hc_end⟩, _⟩ := hPL
    obtain ⟨_, _, ⟨d, hd_mono, hd_mem, hd_start⟩⟩ := hAL
    -- Concatenate c (length r+1) and d (length s+1) to get a (k+1)-chain in 𝓕!
    have hchain : HasChain k 𝓕 := by
      refine ⟨fun i : Fin (k + 1) =>
        if hi : i.val < r + 1 then c ⟨i.val, hi⟩ else d ⟨i.val - (r + 1), by omega⟩, ?_, ?_⟩
      · intro i j hij
        dsimp only
        split_ifs with hi hj hj
        · exact hc_mono (show (⟨i.val, hi⟩ : Fin (r + 1)) < ⟨j.val, hj⟩ from hij)
        · have hle : c ⟨i.val, hi⟩ ⊆ P := by
            rw [← hc_end]
            by_cases heq : i.val = r
            · have : (⟨i.val, hi⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext heq
              rw [this]
            · exact (hc_mono (show (⟨i.val, hi⟩ : Fin (r + 1)) < ⟨r, Nat.lt_succ_self r⟩ by
                show i.val < r; omega)).le
          have hle2 : A ⊆ d ⟨j.val - (r + 1), by omega⟩ := by
            rw [← hd_start]
            by_cases heq : j.val - (r + 1) = 0
            · have : (⟨j.val - (r + 1), by omega⟩ : Fin (s + 1)) = ⟨0, Nat.succ_pos s⟩ := Fin.ext heq
              rw [this]
            · exact (hd_mono (show (⟨0, Nat.succ_pos s⟩ : Fin (s + 1)) < ⟨j.val - (r + 1), by omega⟩ by
                show 0 < j.val - (r + 1); omega)).le
          exact lt_of_le_of_lt hle (lt_of_lt_of_le hPssA hle2)
        · exfalso; omega
        · exact hd_mono (show (⟨i.val - (r + 1), by omega⟩ : Fin (s + 1)) < ⟨j.val - (r + 1), by omega⟩ by
            show i.val - (r + 1) < j.val - (r + 1); omega)
      · intro i
        dsimp only
        split_ifs with hi
        · exact hc_mem _
        · exact hd_mem _
    exact hF.1 hchain
  · -- Coverage: for every T, either ∃ P ∈ 𝓟, P ⊆ T or ∃ Q ∈ 𝓠, Disjoint Q T
    intro T
    let T' : Finset (Fin n) := insert v (T.erase u)
    have hu_not_T' : u ∉ T' := by
      simp [T', huv_ne]
    have hv_mem_T' : v ∈ T' := Finset.mem_insert_self v _
    have hT'_not_F : T' ∉ 𝓕 := fun hmem => hu_not_T' ((huv T' hmem).2 hv_mem_T')
    obtain ⟨a, ha_mono, ha_mem⟩ := hF.2 T' hT'_not_F
    -- T' must occur in the (k+1)-chain a (otherwise a is a (k+1)-chain in 𝓕)
    have hex_j0 : ∃ j0 : Fin (k + 1), a j0 = T' := by
      by_contra hnone
      push Not at hnone
      refine hF.1 ⟨a, ha_mono, fun i => ?_⟩
      rcases Finset.mem_insert.1 (ha_mem i) with heq | hmem
      · exact False.elim (hnone i heq)
      · exact hmem
    obtain ⟨j0, hj0⟩ := hex_j0
    have ha_in_F : ∀ i : Fin (k + 1), i ≠ j0 → a i ∈ 𝓕 := by
      intro i hne
      rcases Finset.mem_insert.1 (ha_mem i) with heq | hmem
      · exact False.elim (hne (ha_mono.injective (heq.trans hj0.symm)))
      · exact hmem
    by_cases hcase : r < j0.val
    · -- Left disjunct: P = a r ∈ 𝓟 and P ⊆ T
      left
      let P := a ⟨r, by omega⟩
      have hP_F : P ∈ 𝓕 := ha_in_F ⟨r, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      have hP_below : HasChainBelow 𝓕 r P := by
        refine ⟨fun i : Fin (r + 1) => a ⟨i.val, by omega⟩, ?_, ?_, rfl⟩
        · intro i j hij; exact ha_mono (show (⟨i.val, by omega⟩ : Fin (k + 1)) < ⟨j.val, by omega⟩ from hij)
        · intro i; exact ha_in_F ⟨i.val, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      have hP_above : HasChainAbove 𝓕 s P := by
        -- Skip j0 among {r, r+1, ..., k}
        let idx : Fin (s + 1) → Fin (k + 1) := fun i =>
          if r + i.val < j0.val then ⟨r + i.val, by omega⟩ else ⟨r + i.val + 1, by omega⟩
        have hidx_mono : StrictMono idx := by
          intro i j hij
          dsimp only [idx]
          split_ifs <;> simp only [Fin.lt_def] <;> omega
        have hidx_ne : ∀ i : Fin (s + 1), idx i ≠ j0 := by
          intro i heq
          have hv := congrArg Fin.val heq
          dsimp only [idx] at hv
          split_ifs at hv with hlt
          · simp only [Fin.val_mk] at hv; omega
          · simp only [Fin.val_mk] at hv; omega
        refine ⟨fun i => a (idx i), ha_mono.comp hidx_mono, fun i => ha_in_F (idx i) (hidx_ne i), ?_⟩
        dsimp only [idx, P]
        rw [if_pos (by omega)]
        simp
      have hP_sub_T' : P ⊆ T' := by
        rw [← hj0]
        exact (ha_mono (show (⟨r, by omega⟩ : Fin (k + 1)) < j0 from hcase)).le
      have huP : u ∉ P := fun hu => hu_not_T' (hP_sub_T' hu)
      have hvP : v ∉ P := fun hv => huP ((huv P hP_F).2 hv)
      have hP_mem_P : P ∈ 𝓟 := Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hP_F, hP_below, hP_above⟩, huP⟩
      refine ⟨P, hP_mem_P, fun x hx => ?_⟩
      have hxT' := hP_sub_T' hx
      rcases Finset.mem_insert.1 hxT' with rfl | hx_er
      · exact False.elim (hvP hx)
      · exact Finset.mem_of_mem_erase hx_er
    · -- Right disjunct: A = a (r + 1) ∈ L, u ∈ A, so Aᶜ ∈ 𝓠 and Disjoint Aᶜ T
      right
      let A := a ⟨r + 1, by omega⟩
      have hA_F : A ∈ 𝓕 := ha_in_F ⟨r + 1, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      have hA_below : HasChainBelow 𝓕 r A := by
        -- Skip j0 among {0, 1, ..., r+1}
        let idx : Fin (r + 1) → Fin (k + 1) := fun i =>
          if i.val < j0.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
        have hidx_mono : StrictMono idx := by
          intro i j hij
          dsimp only [idx]
          split_ifs <;> simp only [Fin.lt_def, Fin.val_mk] <;> omega
        have hidx_ne : ∀ i : Fin (r + 1), idx i ≠ j0 := by
          intro i heq
          have hv := congrArg Fin.val heq
          dsimp only [idx] at hv
          split_ifs at hv with hlt
          · simp only [Fin.val_mk] at hv; omega
          · simp only [Fin.val_mk] at hv; omega
        refine ⟨fun i => a (idx i), ha_mono.comp hidx_mono, fun i => ha_in_F (idx i) (hidx_ne i), ?_⟩
        dsimp only [idx, A]
        rw [if_neg (by omega)]
      have hA_above : HasChainAbove 𝓕 s A := by
        refine ⟨fun i : Fin (s + 1) => a ⟨r + 1 + i.val, by omega⟩, ?_, ?_, ?_⟩
        · intro i j hij
          exact ha_mono (show (⟨r + 1 + i.val, by omega⟩ : Fin (k + 1)) < ⟨r + 1 + j.val, by omega⟩ by
            show r + 1 + i.val < r + 1 + j.val; omega)
        · intro i
          exact ha_in_F ⟨r + 1 + i.val, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        · simp [A]
      have hT'_sub_A : T' ⊆ A := by
        rw [← hj0]
        exact (ha_mono (show j0 < ⟨r + 1, by omega⟩ by show j0.val < r + 1; omega)).le
      have hvA : v ∈ A := hT'_sub_A hv_mem_T'
      have huA : u ∈ A := (huv A hA_F).2 hvA
      have hQ_mem : Aᶜ ∈ 𝓠 :=
        Finset.mem_image.2 ⟨A, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hA_F, hA_below, hA_above⟩, huA⟩, rfl⟩
      refine ⟨Aᶜ, hQ_mem, Finset.disjoint_left.2 fun x hxAc hxT => ?_⟩
      have hx_not_A : x ∉ A := Finset.mem_compl.1 hxAc
      by_cases hxu : x = u
      · subst hxu; exact hx_not_A huA
      · have hxT' : x ∈ T' := Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxu, hxT⟩)
        exact hx_not_A (hT'_sub_A hxT')
  · -- Width of 𝓟: ∀ P ∈ 𝓟, (k - 1) / 2 ≤ P.card
    intro P hP
    rw [Finset.mem_filter, Finset.mem_filter] at hP
    obtain ⟨⟨_, ⟨c, hc_mono, _, hc_end⟩, _⟩, _⟩ := hP
    have hle := card_ge_of_strictMono c hc_mono ⟨r, Nat.lt_succ_self r⟩
    rw [hc_end] at hle
    exact hle
  · -- Width of 𝓠: ∀ Q ∈ 𝓠, (k - 1) / 2 ≤ Q.card
    intro Q hQ
    rw [Finset.mem_image] at hQ
    obtain ⟨A, hA, rfl⟩ := hQ
    rw [Finset.mem_filter, Finset.mem_filter] at hA
    obtain ⟨⟨_, _, ⟨d, hd_mono, _, hd_start⟩⟩, _⟩ := hA
    have hle := card_add_le_of_strictMono d hd_mono ⟨s, Nat.lt_succ_self s⟩
    rw [hd_start] at hle
    simp only [Fin.val_mk] at hle
    have htop : (d ⟨s, Nat.lt_succ_self s⟩).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (d ⟨s, Nat.lt_succ_self s⟩)
    have hcompl : Aᶜ.card = n - A.card := by
      simpa [Fintype.card_fin] using Finset.card_compl A
    omega

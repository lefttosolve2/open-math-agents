import OMAStatements.S_arxiv_2511_02760

open OMA.S_arxiv_2511_02760

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_02760.main := by
  classical
  intro V E r s H hhered hsat
  constructor
  · intro huniv
    constructor
    · -- HasDistinctDetours r s H
      intro n v e hpath hinj hbd
      have hpathU : PathIn r s Set.univ n v e := ⟨fun _ _ => Set.mem_univ _, hpath.2⟩
      have hbdU : ∀ m, n = some m → ∀ a, r a = v m → s a ∉ (Set.univ : Set V) := by
        intro m hnm a hra _
        have hvm : v m ∈ H := hpath.1 m (fun m' hm' => by rw [hnm] at hm'; cases Option.some.inj hm'; exact le_rfl)
        exact hbd m hnm a hra (hhered a (hra.symm ▸ hvm))
      obtain ⟨m, w, f, hdetU, ⟨i, hi, hw0⟩, ⟨j, hj, hwm⟩, ⟨k, hkm, hk_ne⟩⟩ :=
        huniv n v e hpathU hinj hbdU
      have hwH : ∀ t, Within (some m) t → w t ∈ H := by
        intro t ht
        have htm : t ≤ m := ht m rfl
        induction t with
        | zero =>
          rw [hw0]
          exact hpath.1 i hi
        | succ t ih =>
          have ht_le : t ≤ m := by omega
          have hwt : w t ∈ H := ih (fun m' hm' => by cases Option.some.inj hm'; exact ht_le) ht_le
          obtain ⟨a, _, hra, hsa⟩ := hdetU.2 t (fun m' hm' => by cases Option.some.inj hm'; exact htm)
          rw [← hsa]
          exact hhered a (hra.symm ▸ hwt)
      exact ⟨m, w, f, ⟨hwH, hdetU.2⟩, ⟨i, hi, hw0⟩, ⟨j, hj, hwm⟩, ⟨k, hkm, hk_ne⟩⟩
    · -- HasDistinctDetours r s Hᶜ
      intro n v e hpath hinj hbd
      have hpathU : PathIn r s Set.univ n v e := ⟨fun _ _ => Set.mem_univ _, hpath.2⟩
      have hbdU : ∀ m, n = some m → ∀ a, r a = v m → s a ∉ (Set.univ : Set V) := by
        intro m hnm a hra _
        have hvm : v m ∉ H := hpath.1 m (fun m' hm' => by rw [hnm] at hm'; cases Option.some.inj hm'; exact le_rfl)
        have hall : ∀ b, r b = v m → s b ∈ H := by
          intro b hrb
          by_contra hnb
          exact hbd m hnm b hrb hnb
        exact hvm (hsat (v m) ⟨a, hra⟩ hall)
      obtain ⟨m, w, f, hdetU, ⟨i, hi, hw0⟩, ⟨j, hj, hwm⟩, ⟨k, hkm, hk_ne⟩⟩ :=
        huniv n v e hpathU hinj hbdU
      have hwHc : ∀ t, Within (some m) t → w t ∈ Hᶜ := by
        intro t ht
        have htm : t ≤ m := ht m rfl
        have hdown : ∀ d : ℕ, d ≤ m → w (m - d) ∉ H := by
          intro d
          induction d with
          | zero =>
            intro _
            simpa [hwm] using hpath.1 j hj
          | succ d ih =>
            intro hdm hmem
            have hd_le : d ≤ m := by omega
            have hnext : w (m - d) ∉ H := ih hd_le
            have hstep_le : m - (d + 1) + 1 ≤ m := by omega
            obtain ⟨a, _, hra, hsa⟩ := hdetU.2 (m - (d + 1)) (fun m' hm' => by cases Option.some.inj hm'; exact hstep_le)
            have heq_idx : m - (d + 1) + 1 = m - d := by omega
            rw [heq_idx] at hsa
            exact hnext (hsa ▸ hhered a (hra.symm ▸ hmem))
        have h1 := hdown (m - t) (Nat.sub_le m t)
        simpa [Nat.sub_sub_self htm] using h1
      exact ⟨m, w, f, ⟨hwHc, hdetU.2⟩, ⟨i, hi, hw0⟩, ⟨j, hj, hwm⟩, ⟨k, hkm, hk_ne⟩⟩
  · rintro ⟨hH, hHc⟩ n v e hpath hinj hbd
    by_cases hex : ∃ i, Within n i ∧ v i ∈ H
    · let i0 : ℕ := Nat.find hex
      have hi0_spec : Within n i0 ∧ v i0 ∈ H := Nat.find_spec hex
      have hi0_min : ∀ l < i0, Within n l → v l ∉ H := fun l hl hwl hv =>
        Nat.find_min hex hl ⟨hwl, hv⟩
      let n' : Option ℕ := n.map (fun m => m - i0)
      let v' : ℕ → V := fun k => v (i0 + k)
      let e' : ℕ → Option E := fun k => e (i0 + k)
      have hwithin' : ∀ k, Within n' k ↔ Within n (i0 + k) := by
        intro k
        cases n with
        | none => simp [n', Within]
        | some m =>
          have hi0m : i0 ≤ m := hi0_spec.1 m rfl
          constructor
          · intro h m' hm'
            cases Option.some.inj hm'
            have h1 := h (m - i0) rfl
            omega
          · intro h m' hm'
            have hm_eq : m - i0 = m' := Option.some.inj hm'
            have h1 := h m rfl
            omega
      have hv'H : ∀ k, Within n' k → v' k ∈ H := by
        intro k hk
        induction k with
        | zero => exact hi0_spec.2
        | succ k ih =>
          have hwk : Within n' k := by
            rw [hwithin'] at hk ⊢
            intro m hm; have := hk m hm; omega
          have hvk : v' k ∈ H := ih hwk
          have hstep : Within n (i0 + k + 1) := by
            have := (hwithin' (k + 1)).mp hk
            simpa [Nat.add_assoc] using this
          obtain ⟨a, _, hra, hsa⟩ := hpath.2 (i0 + k) hstep
          have : v' (k + 1) = s a := by simpa [v', Nat.add_assoc] using hsa.symm
          rw [this]
          exact hhered a (hra.symm ▸ hvk)
      have hpath' : PathIn r s H n' v' e' := by
        refine ⟨hv'H, fun k hk => ?_⟩
        have hstep : Within n (i0 + k + 1) := by
          have := (hwithin' (k + 1)).mp hk
          simpa [Nat.add_assoc] using this
        obtain ⟨a, he, hra, hsa⟩ := hpath.2 (i0 + k) hstep
        exact ⟨a, he, hra, by simpa [v', Nat.add_assoc] using hsa⟩
      have hinj' : Set.InjOn v' {k | Within n' k} := by
        intro a ha b hb hab
        have ha' : Within n (i0 + a) := (hwithin' a).mp ha
        have hb' : Within n (i0 + b) := (hwithin' b).mp hb
        have heq := hinj ha' hb' hab
        omega
      have hbd' : ∀ m', n' = some m' → ∀ a, r a = v' m' → s a ∉ H := by
        intro m' hm' a hra _
        cases n with
        | none => simp [n'] at hm'
        | some m =>
          simp only [n', Option.map_some, Option.some.injEq] at hm'
          have hi0m : i0 ≤ m := hi0_spec.1 m rfl
          have heqm : i0 + m' = m := by omega
          have hra' : r a = v m := by simpa [v', heqm] using hra
          exact hbd m rfl a hra' (Set.mem_univ _)
      obtain ⟨m, w, f, hdetH, ⟨i', hi', hw0⟩, ⟨j', hj', hwm⟩, ⟨k, hkm, hk_ne⟩⟩ :=
        hH n' v' e' hpath' hinj' hbd'
      refine ⟨m, w, f, ⟨fun _ _ => Set.mem_univ _, hdetH.2⟩,
        ⟨i0 + i', (hwithin' i').mp hi', hw0⟩,
        ⟨i0 + j', (hwithin' j').mp hj', hwm⟩,
        ⟨k, hkm, fun l hl heq => ?_⟩⟩
      by_cases hli : l < i0
      · have hwl : Within n l := fun m' hm' => by have := hl m' hm'; omega
        have hvl_notH : v l ∉ H := hi0_min l hli hwl
        obtain ⟨a, hfk, hra, _⟩ := hdetH.2 k (fun m' hm' => by cases Option.some.inj hm'; omega)
        obtain ⟨b, hel, hrb, _⟩ := hpath.2 l hl
        rw [hfk, hel] at heq
        have hab : a = b := Option.some.inj heq
        have hwkH : w k ∈ H := hdetH.1 k (fun m' hm' => by cases Option.some.inj hm'; omega)
        rw [← hra, hab, hrb] at hwkH
        exact hvl_notH hwkH
      · have hge : i0 ≤ l := by omega
        have hl' : Within n' (l - i0 + 1) := by
          rw [hwithin']
          have hidx : i0 + (l - i0 + 1) = l + 1 := by omega
          rwa [hidx]
        have heq' : f k = e' (l - i0) := by
          simpa [e', Nat.add_sub_cancel' hge] using heq
        exact hk_ne (l - i0) hl' heq'
    · push_neg at hex
      have hpathHc : PathIn r s Hᶜ n v e := ⟨fun i hi => hex i hi, hpath.2⟩
      have hbdHc : ∀ m, n = some m → ∀ a, r a = v m → s a ∉ Hᶜ := fun m hm a hra _ =>
        hbd m hm a hra (Set.mem_univ _)
      obtain ⟨m, w, f, hdetHc, h1, h2, h3⟩ := hHc n v e hpathHc hinj hbdHc
      exact ⟨m, w, f, ⟨fun _ _ => Set.mem_univ _, hdetHc.2⟩, h1, h2, h3⟩

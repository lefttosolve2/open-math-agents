import FormalConjectures.ErdosProblems.«150»

/-! Seymour's lower bound $c(3m+2) \ge 3^m$ via $m$ paths of length 4. -/

-- This shortens the proof originally submitted by Genbox in PR #217.

open SimpleGraph

theorem OMA.solution : type_of% @Erdos150.erdos_150.variants.seymour := by
  intro m
  let L : Fin (3 * m + 2) := ⟨3 * m, by omega⟩
  let R : Fin (3 * m + 2) := ⟨3 * m + 1, by omega⟩
  let p (i : Fin m) (k : ℕ) : Fin (3 * m + 2) :=
    ⟨if 1 ≤ k ∧ k ≤ 3 then 3 * i + k - 1 else if k = 0 then 3 * m else 3 * m + 1, by split_ifs <;> omega⟩
  let G : SimpleGraph (Fin (3 * m + 2)) :=
    fromRel fun a b => ∃ (i : Fin m) (k : ℕ), k < 4 ∧ a = p i k ∧ b = p i (k + 1)
  let T (f : Fin m → Fin 3) : Set (Fin (3 * m + 2)) :=
    Set.range fun i => p i ((f i).1 + 1)
  have hp_eq {i i' : Fin m} {k k' : ℕ} (hk' : 1 ≤ k' ∧ k' ≤ 3) (h : p i k = p i' k') :
      i = i' ∧ k = k' := by
    have h := congrArg Fin.val h
    dsimp [p] at h; split_ifs at h <;> omega
  have hmem (f : Fin m → Fin 3) (i : Fin m) (k : ℕ) : p i k ∈ T f ↔ k = (f i).1 + 1 :=
    ⟨fun ⟨i', hi'⟩ => by obtain ⟨rfl, rfl⟩ := hp_eq (by omega) hi'.symm; rfl,
     fun h => ⟨i, h ▸ rfl⟩⟩
  have hLR {f} : L ∉ T f ∧ R ∉ T f :=
    ⟨fun ⟨i, h⟩ => by have := (hmem f i 0).1 ⟨i, h⟩; omega, fun ⟨i, h⟩ => by have := (hmem f i 4).1 ⟨i, h⟩; omega⟩
  have hadj (i : Fin m) (k : ℕ) (hk : k < 4) : G.Adj (p i k) (p i (k + 1)) :=
    ⟨fun h => by
      have := congrArg Fin.val h
      dsimp [p] at this; split_ifs at this <;> omega,
     Or.inl ⟨i, k, hk, rfl, rfl⟩⟩
  have hcut (f : Fin m → Fin 3) : Erdos150.IsMinimalCut G (T f) := by
    refine ⟨fun hcon => ?_, fun S hS => ?_⟩
    · let left (v : Fin (3 * m + 2)) : Prop := v.1 = 3 * m ∨ ∃ i, ∃ k ≤ (f i).1, v = p i k
      have hleft (i : Fin m) (k : ℕ) : left (p i k) ↔ k ≤ (f i).1 := by
        refine ⟨?_, fun hk => Or.inr ⟨i, k, hk, rfl⟩⟩
        rintro (h | ⟨i', _ | k', hk', h⟩)
        · dsimp [p] at h; split_ifs at h <;> omega
        · have h := congrArg Fin.val h; dsimp [p] at h; split_ifs at h <;> omega
        · obtain ⟨rfl, rfl⟩ := hp_eq (by omega) h; exact hk'
      obtain ⟨w⟩ := hcon ⟨L, hLR.1⟩ ⟨R, hLR.2⟩
      obtain ⟨⟨⟨⟨_, ha⟩, _, hb⟩, h⟩, -, h1, h2⟩ :=
        w.exists_boundary_dart {v | left v.1} (Or.inl rfl) fun h => by
          rcases h with h | ⟨i, k, hk, h⟩
          · dsimp [R] at h; omega
          · have := (hleft i 4).1 (Or.inr ⟨i, k, hk, h⟩); omega
      rcases h.2 with ⟨i, k, -, rfl, rfl⟩ | ⟨i, k, -, rfl, rfl⟩ <;>
        simp only [Set.mem_ofPred, hleft, hmem, Set.mem_compl_iff] at ha hb h1 h2 <;> omega
    · have hL : L ∉ S := fun h => hLR.1 (hS.1 h)
      have hR : R ∉ S := fun h => hLR.2 (hS.1 h)
      have hfree (i : Fin m) (k : ℕ) (hk : k ≠ (f i).1 + 1) : p i k ∉ S :=
        fun h => hk ((hmem f i k).mp (hS.1 h))
      have hseg (i : Fin m) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 4)
          (h : ∀ k, a ≤ k → k ≤ b → p i k ∉ S) :
          (G.induce Sᶜ).Reachable ⟨p i a, h a le_rfl hab⟩ ⟨p i b, h b hab le_rfl⟩ := by
        induction b, hab using Nat.le_induction with
        | base => rfl
        | succ k hak ih =>
          exact (ih (by omega) fun t ht1 ht2 => h t ht1 (by omega)).trans
            (Adj.reachable (hadj i k (by omega)))
      obtain ⟨_, ⟨i₀, rfl⟩, hi₀⟩ := Set.exists_of_ssubset hS
      have hLR' : (G.induce Sᶜ).Reachable ⟨L, hL⟩ ⟨R, hR⟩ :=
        hseg i₀ 0 4 (by omega) le_rfl fun k _ _ =>
          if hk : k = _ then hk ▸ hi₀ else hfree i₀ k hk
      have hfromL (v : ↥Sᶜ) : (G.induce Sᶜ).Reachable ⟨L, hL⟩ v := by
        rcases v with ⟨v, hv⟩
        by_cases hv1 : v.1 < 3 * m
        · obtain ⟨i, k, h1, h3, rfl⟩ : ∃ i k, 1 ≤ k ∧ k ≤ 3 ∧ p i k = v :=
            ⟨⟨v / 3, by omega⟩, v % 3 + 1, by omega, by omega, Fin.ext (by dsimp [p]; split_ifs <;> omega)⟩
          by_cases hk : k ≤ (f i).1 + 1
          · exact hseg i 0 k (by omega) (by omega) fun t _ htk =>
              if ht : t = k then ht ▸ hv else hfree i t (by omega)
          · exact hLR'.trans (hseg i k 4 (by omega) le_rfl fun t _ _ => hfree i t (by omega)).symm
        · by_cases hv2 : v.1 = 3 * m
          · obtain rfl : v = L := Fin.ext hv2; rfl
          · obtain rfl : v = R := Fin.ext (by dsimp [R]; omega); exact hLR'
      exact fun a b => (hfromL a).symm.trans (hfromL b)
  exact le_csSup_of_le (Set.finite_range _).bddAbove ⟨G, rfl⟩ (by
    simpa using Set.ncard_le_ncard_of_injOn T (fun f _ => hcut f) (s := .univ) fun f _ g _ h =>
      funext fun i => Fin.ext (Nat.succ.inj ((hmem g i _).mp (h ▸ ⟨i, rfl⟩))))

import OMAStatements.S_mo_486368
import Mathlib

/-!
Lower bound: each move adds at most one cell to the body, a start has 3 cells and a win needs 255.
Upper bound: along a boustrophedon Hamiltonian path of the board the snake eats at every move,
the next apple always being the next cell of the path.
-/

open OMA.S_mo_486368 in
theorem OMA.solution : type_of% @OMA.S_mo_486368.main := by
  constructor
  · show WinsIn 252
    have key : ∃ c : ℕ → Cell,
        (∀ k, k < 254 → Adjacent (c k) (c (k + 1))) ∧
        (∀ i j, i < 255 → j < 255 → c i = c j → i = j) ∧
        Adjacent (c 2) (c 1) ∧ Adjacent (c 1) (c 0) := by
      refine ⟨fun k => (⟨(k / 17) % 15, Nat.mod_lt _ (by norm_num)⟩,
                ⟨if (k / 17) % 2 = 0 then k % 17 else 16 - k % 17, by split_ifs <;> omega⟩),
              ?_, ?_, ?_, ?_⟩
      · unfold Adjacent
        decide +kernel
      · intro i j hi hj h
        have h1 := congrArg (fun p : Cell => p.1.val) h
        have h2 := congrArg (fun p : Cell => p.2.val) h
        dsimp only at h1 h2
        split_ifs at h2 <;> omega
      · unfold Adjacent
        decide +kernel
      · unfold Adjacent
        decide +kernel
    obtain ⟨c, hA, hB, h21, h10⟩ := key
    obtain ⟨body, hbody⟩ : ∃ body : ℕ → List Cell,
        ∀ k, body k = c k :: (List.range k).reverse.map c := ⟨_, fun _ => rfl⟩
    obtain ⟨nxt, hnxt1, hnxt2⟩ : ∃ nxt : ℕ → Option Cell,
        (∀ k, k < 254 → nxt k = some (c (k + 1))) ∧ nxt 254 = none :=
      ⟨fun k => if k < 254 then some (c (k + 1)) else none, fun _ hk => if_pos hk,
        if_neg (by norm_num)⟩
    have hlen : ∀ k, (body k).length = k + 1 := by
      intro k
      rw [hbody]
      simp
    have hmem : ∀ k x, x ∈ body k ↔ ∃ i, i ≤ k ∧ c i = x := by
      intro k x
      rw [hbody]
      simp only [List.mem_cons, List.mem_map, List.mem_reverse, List.mem_range]
      constructor
      · rintro (h | ⟨i, hi, h⟩)
        · exact ⟨k, le_refl _, h.symm⟩
        · exact ⟨i, by omega, h⟩
      · rintro ⟨i, hi, h⟩
        rcases Nat.lt_or_ge i k with hik | hik
        · exact Or.inr ⟨i, hik, h⟩
        · left
          rw [← h, show i = k by omega]
    have hsucc : ∀ k, body (k + 1) = c (k + 1) :: body k := by
      intro k
      simp [hbody, List.range_succ]
    have hfree : ∀ k, k < 254 → c (k + 1) ∉ body k := by
      intro k hk hm
      obtain ⟨i, hi, he⟩ := (hmem k _).1 hm
      have := hB i (k + 1) (by omega) (by omega) he
      omega
    have hnd : ∀ k, k < 255 → (body k).Nodup := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [hbody]
        simp
      | succ k ih =>
        intro hk
        rw [hsucc k, List.nodup_cons]
        exact ⟨hfree k (by omega), ih (by omega)⟩
    have hrun : ∀ m k, k + m = 254 → Runs m (body k, nxt k) (body 254, none) := by
      intro m
      induction m with
      | zero =>
        intro k hk
        obtain rfl : k = 254 := by omega
        rw [hnxt2]
        exact Runs.nil _
      | succ m ih =>
        intro k hk
        have h1 := ih (k + 1) (by omega)
        have hs : AppleFor (body (k + 1)) (nxt (k + 1)) := by
          unfold AppleFor
          rcases Nat.lt_or_ge (k + 1) 254 with h | h
          · exact Or.inr ⟨c (k + 1 + 1), hnxt1 (k + 1) h, hfree (k + 1) h⟩
          · have e : k + 1 = 254 := by omega
            refine Or.inl ⟨?_, ?_⟩
            · rw [hlen, e]
            · rw [e]
              exact hnxt2
        have hf := hfree k (by omega)
        rw [hsucc k, hbody k] at h1 hs
        rw [hbody k] at hf
        rw [hnxt1 k (by omega), hbody k]
        exact Runs.cons (Move.eat (hA k (by omega)) hf hs) h1
    refine ⟨(body 2, nxt 2), (body 254, none), ?_, hrun 252 2 rfl, hnd 254 (by norm_num),
      hlen 254⟩
    refine ⟨c 2, c 1, c 0, ?_, h21, h10, fun h => ?_, ?_⟩
    · show body 2 = _
      rw [hbody]
      rfl
    · have := hB 2 0 (by norm_num) (by norm_num) h
      omega
    · exact Or.inr ⟨c 3, hnxt1 2 (by norm_num), hfree 2 (by norm_num)⟩
  · intro n hn
    obtain ⟨s, t, ⟨x, y, z, hs, -⟩, hr, -, ht⟩ := hn
    have hM : ∀ s t : State, Move s t → t.1.length ≤ s.1.length + 1 := by
      intro s t h
      cases h with
      | eat _ _ _ => exact le_refl _
      | advance _ _ _ =>
        simp only [List.length_cons, List.length_dropLast]
        omega
    have hR : ∀ n s t, Runs n s t → t.1.length ≤ s.1.length + n := by
      intro n s t h
      induction h with
      | nil _ => omega
      | cons hm _ ih =>
        have := hM _ _ hm
        omega
    have h3 : s.1.length = 3 := by
      rw [hs]
      rfl
    have := hR _ _ _ hr
    omega
